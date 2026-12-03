//! Staged verification against signatures made by OpenSSL (`PQS_OPENSSL`, 3.5 or later).
use basalt_slh::{
    receipt::{binding, proves, start, step, Fault, RECEIPT_LEN, VERIFIED},
    verify, HEAD_LEN, LAYER_LEN,
};
use std::{env, fs, path::PathBuf, process::Command};

struct Signer {
    dir: PathBuf,
    key: [u8; 32],
}

fn openssl(args: &[&str]) {
    let binary = env::var("PQS_OPENSSL").unwrap_or_else(|_| "openssl".into());
    let status = Command::new(binary).args(args).status().unwrap();
    assert!(status.success(), "{args:?}");
}

impl Signer {
    fn new(name: &str) -> Self {
        let dir = env::temp_dir().join(format!("basalt-slh-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let (pem, der) = (dir.join("key.pem"), dir.join("pub.der"));
        let (pem, der) = (pem.to_str().unwrap(), der.to_str().unwrap());
        openssl(&["genpkey", "-algorithm", "SLH-DSA-SHA2-128s", "-out", pem]);
        openssl(&[
            "pkey", "-in", pem, "-pubout", "-outform", "DER", "-out", der,
        ]);
        let der = fs::read(der).unwrap();
        Self {
            key: der[der.len() - 32..].try_into().unwrap(),
            dir,
        }
    }

    fn sign(&self, context: &[u8], message: &[u8]) -> [u8; 7856] {
        let (input, output) = (self.dir.join("message"), self.dir.join("signature"));
        fs::write(&input, message).unwrap();
        let hex: String = context.iter().map(|byte| format!("{byte:02x}")).collect();
        let key = self.dir.join("key.pem");
        let option = format!("hexcontext-string:{hex}");
        let mut args = vec![
            "pkeyutl",
            "-sign",
            "-rawin",
            "-inkey",
            key.to_str().unwrap(),
        ];
        args.extend([
            "-in",
            input.to_str().unwrap(),
            "-out",
            output.to_str().unwrap(),
        ]);
        if !context.is_empty() {
            args.extend(["-pkeyopt", &option]);
        }
        openssl(&args);
        fs::read(output).unwrap().try_into().unwrap()
    }
}

impl Drop for Signer {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// Runs the three-part path and returns the receipt, or the fault of the failing part.
fn staged(
    key: &[u8; 32],
    context: &[u8],
    message: &[u8],
    signature: &[u8],
    split: usize,
) -> Result<[u8; RECEIPT_LEN], Fault> {
    let mut state = [0; RECEIPT_LEN];
    start(&mut state, key, context, message, &signature[..HEAD_LEN])?;
    let middle = HEAD_LEN + split * LAYER_LEN;
    step(&mut state, &signature[HEAD_LEN..middle])?;
    step(&mut state, &signature[middle..])?;
    Ok(state)
}

#[test]
fn staged_matches_whole() {
    let signer = Signer::new("staged");
    let wallet = b"Basalt/wallet/2".as_slice();
    let cases: [(&[u8], Vec<u8>); 5] = [
        (wallet, vec![7; 32]),
        (b"", vec![1]),
        (&[9; 255], vec![1]),
        (&[9; 255], vec![3; 256]),
        (b"Example/session/1", vec![5; 100]),
    ];
    for (context, message) in &cases {
        let signature = signer.sign(context, message);
        assert!(verify(&signer.key, context, message, &signature));
        let expected = binding(context, message).unwrap();
        for split in 1..7 {
            let Ok(state) = staged(&signer.key, context, message, &signature, split) else {
                panic!("split {split}");
            };
            assert_eq!(state[0], VERIFIED);
            assert!(proves(&state, &signer.key, &expected));
        }

        let other = binding(b"other", message).unwrap();
        let Ok(state) = staged(&signer.key, context, message, &signature, 4) else {
            panic!("split 4");
        };
        assert!(!proves(&state, &signer.key, &other));
        assert!(!proves(&state, &[1; 32], &expected));
        assert!(!proves(&state[..92], &signer.key, &expected));

        assert!(!verify(&signer.key, b"other", message, &signature));
        assert!(matches!(
            staged(&signer.key, b"other", message, &signature, 4),
            Err(Fault::Signature)
        ));
        for position in [
            0,
            16,
            HEAD_LEN - 1,
            HEAD_LEN,
            HEAD_LEN + 4 * LAYER_LEN,
            7855,
        ] {
            let mut changed = signature;
            changed[position] ^= 1;
            assert!(!verify(&signer.key, context, message, &changed));
            assert!(matches!(
                staged(&signer.key, context, message, &changed, 4),
                Err(Fault::Signature)
            ));
        }
    }
}

#[test]
fn steps_keep_their_order() {
    let signer = Signer::new("order");
    let (context, message) = (b"Basalt/wallet/2".as_slice(), [7; 32]);
    let signature = signer.sign(context, &message);
    let layers = &signature[HEAD_LEN..];

    let mut state = [0; RECEIPT_LEN];
    assert!(matches!(step(&mut state, layers), Err(Fault::State)));
    assert!(matches!(
        start(
            &mut [0; 92],
            &signer.key,
            context,
            &message,
            &signature[..HEAD_LEN]
        ),
        Err(Fault::State)
    ));
    assert!(matches!(
        start(
            &mut state,
            &signer.key,
            context,
            &message,
            &signature[..HEAD_LEN - 1]
        ),
        Err(Fault::Input)
    ));
    assert!(matches!(
        start(
            &mut state,
            &signer.key,
            context,
            &[0; 257],
            &signature[..HEAD_LEN]
        ),
        Err(Fault::Input)
    ));
    assert_eq!(state, [0; RECEIPT_LEN]);

    assert!(start(
        &mut state,
        &signer.key,
        context,
        &message,
        &signature[..HEAD_LEN]
    )
    .is_ok());
    let begun = state;
    for bad in [
        &layers[..0],
        &layers[..LAYER_LEN - 1],
        &layers[..LAYER_LEN + 1],
    ] {
        assert!(matches!(step(&mut state, bad), Err(Fault::Input)));
    }
    // Layers out of order do not reach the root, and a failed step writes nothing.
    assert!(step(&mut state, &layers[..3 * LAYER_LEN]).is_ok());
    let midway = state;
    assert!(matches!(
        step(&mut state, &layers[..4 * LAYER_LEN]),
        Err(Fault::Signature)
    ));
    assert!(matches!(
        step(&mut state, &layers[2 * LAYER_LEN..]),
        Err(Fault::Input)
    ));
    assert_eq!(state, midway);
    assert!(!proves(
        &state,
        &signer.key,
        &binding(context, &message).unwrap()
    ));

    assert!(step(&mut state, &layers[3 * LAYER_LEN..]).is_ok());
    assert_eq!(state[0], VERIFIED);
    assert!(matches!(
        step(&mut state, &layers[..LAYER_LEN]),
        Err(Fault::State)
    ));

    // Starting again replaces a verified receipt.
    assert!(start(
        &mut state,
        &signer.key,
        context,
        &message,
        &signature[..HEAD_LEN]
    )
    .is_ok());
    assert_eq!(state, begun);
}
