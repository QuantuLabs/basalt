//! Independent C/OpenSSL oracle; link only through run-parity.sh.
use std::{
    fs::{self, OpenOptions},
    io::Write,
    time::Instant,
};
unsafe extern "C" {
    fn qsign_verify(
        pk: *const u8,
        plen: usize,
        msg: *const u8,
        mlen: usize,
        sig: *const u8,
        slen: usize,
        stats: *mut u64,
    ) -> i32;
    fn qsign_verify_ctx(
        pk: *const u8,
        plen: usize,
        ctx: *const u8,
        clen: usize,
        msg: *const u8,
        mlen: usize,
        sig: *const u8,
        slen: usize,
        stats: *mut u64,
    ) -> i32;
}
struct Vector {
    name: String,
    valid: bool,
    pk: Vec<u8>,
    msg: Vec<u8>,
    sig: Vec<u8>,
}
fn hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
fn log(s: &str) {
    let path = std::env::var("PARITY_JOURNAL").unwrap();
    let mut f = OpenOptions::new()
        .append(true)
        .create(true)
        .open(path)
        .unwrap();
    writeln!(f, "{:?} {s}", std::time::SystemTime::now()).unwrap();
    f.sync_data().unwrap();
    eprintln!("{s}");
}
fn check(pk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8], label: &str) -> bool {
    let mut stats = [0u64; 3];
    let c = unsafe {
        if ctx.is_empty() {
            qsign_verify(
                pk.as_ptr(),
                pk.len(),
                msg.as_ptr(),
                msg.len(),
                sig.as_ptr(),
                sig.len(),
                stats.as_mut_ptr(),
            )
        } else {
            qsign_verify_ctx(
                pk.as_ptr(),
                pk.len(),
                ctx.as_ptr(),
                ctx.len(),
                msg.as_ptr(),
                msg.len(),
                sig.as_ptr(),
                sig.len(),
                stats.as_mut_ptr(),
            )
        }
    } != 0;
    let r = match (pk.try_into(), sig.try_into()) {
        (Ok(pk), Ok(sig)) => basalt_slh::verify(pk, ctx, msg, sig),
        _ => false,
    };
    assert_eq!(
        r, c,
        "difference at {label}: pk={pk:02x?} ctx={ctx:02x?} msg={msg:02x?} sig={sig:02x?}"
    );
    if pk.len() == 32 && sig.len() == 7856 && ctx.len() <= 255 && msg.len() <= 256 {
        assert!(
            stats[0] > 1000,
            "oracle did not fully verify {label}: {stats:?}"
        );
    }
    r
}
fn next(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}
#[test]
fn parity() {
    let vectors: Vec<Vector> = fs::read_to_string(std::env::var("PARITY_CORPUS").unwrap())
        .unwrap()
        .lines()
        .map(|l| {
            let v: Vec<_> = l.split('\t').collect();
            assert_eq!(v.len(), 5);
            Vector {
                name: v[0].into(),
                valid: match v[1] {
                    "valid" => true,
                    "invalid" => false,
                    _ => panic!(),
                },
                pk: hex(v[2]),
                msg: hex(v[3]),
                sig: hex(v[4]),
            }
        })
        .collect();
    assert_eq!(vectors.iter().filter(|v| v.valid).count(), 129);
    assert_eq!(vectors.iter().filter(|v| !v.valid).count(), 17);
    for v in &vectors {
        assert_eq!(
            check(&v.pk, &[], &v.msg, &v.sig, &v.name),
            v.valid,
            "{}",
            v.name
        );
        if v.name.starts_with("acvp") && v.sig.len() != 7856 {
            log(&format!("{}: short-length ACVP boundary rejection ({} bytes), not cryptographic ACVP validation",v.name,v.sig.len()));
        }
    }
    let contextual = vectors
        .iter()
        .find(|v| v.name == "openssl-invalid-wrong-context")
        .unwrap();
    assert!(check(
        &contextual.pk,
        b"corpus",
        &contextual.msg,
        &contextual.sig,
        "positive corpus context"
    ));
    assert!(!check(
        &contextual.pk,
        b"wrong",
        &contextual.msg,
        &contextual.sig,
        "wrong context"
    ));
    let base = vectors
        .iter()
        .find(|v| v.valid && v.msg.len() == 256)
        .unwrap();
    for n in [0, 1, 254, 255, 256] {
        let ctx = vec![42; n];
        assert_eq!(
            check(
                &base.pk,
                &ctx,
                &base.msg,
                &base.sig,
                &format!("ctx length {n}")
            ),
            n == 0
        );
    }
    for n in [0, 1, 255, 256, 257] {
        let msg = vec![42; n];
        assert!(!check(
            &base.pk,
            &[],
            &msg,
            &base.sig,
            &format!("msg length {n}")
        ));
    }
    for n in [0, 31, 33] {
        assert!(!check(&vec![0; n], &[], &base.msg, &base.sig, "pk length"));
    }
    for n in [0, 7855, 7857] {
        assert!(!check(
            &base.pk,
            &[],
            &base.msg,
            &vec![0; n],
            "signature length"
        ));
    }
    log("corpus=129 accepted/17 rejected; context positive and boundary checks passed");
    let seed = 0x6a09e667f3bcc909u64;
    let mut rng = seed;
    let start = Instant::now();
    let positives: Vec<_> = vectors.iter().filter(|v| v.valid).collect();
    log(&format!("mutation start seed={seed:#x}; count=200000; single native worker; all canonical sizes/in-range lengths"));
    // Encode the case index into signature bytes: unique inputs even if mutation choices repeat.
    for i in 0..200_000u64 {
        let v = positives[(next(&mut rng) as usize) % positives.len()];
        let mut pk = v.pk.clone();
        let mut sig = v.sig.clone();
        let mut msg = v.msg.clone();
        let ctx = if i % 4 == 0 {
            vec![(next(&mut rng) & 255) as u8; (next(&mut rng) % 256) as usize]
        } else {
            Vec::new()
        };
        match i % 4 {
            0 | 1 => {
                for _ in 0..1 + next(&mut rng) % 8 {
                    let at = next(&mut rng) as usize % 7856;
                    sig[at] ^= 1 << (next(&mut rng) % 8);
                }
            }
            2 => {
                let at = next(&mut rng) as usize % 32;
                pk[at] ^= 1 << (next(&mut rng) % 8);
            }
            _ => {
                msg.resize((next(&mut rng) % 257) as usize, 0);
                if !msg.is_empty() {
                    let at = next(&mut rng) as usize % msg.len();
                    msg[at] ^= 1 << (next(&mut rng) % 8);
                }
            }
        }
        sig[..8].copy_from_slice(&i.to_le_bytes());
        check(&pk, &ctx, &msg, &sig, &format!("seed={seed:#x} index={i}"));
        if i % 1000 == 0 {
            assert!(check(&v.pk, &[], &v.msg, &v.sig, "interleaved positive"));
            assert!(check(
                &contextual.pk,
                b"corpus",
                &contextual.msg,
                &contextual.sig,
                "interleaved contextual positive"
            ));
        }
        if (i + 1) % 10_000 == 0 {
            let elapsed = start.elapsed().as_secs_f64();
            log(&format!(
                "seed={seed:#x} completed={} elapsed={elapsed:.2}s estimated_remaining={:.2}s",
                i + 1,
                elapsed * (200000 - (i + 1)) as f64 / (i + 1) as f64
            ));
        }
    }
    log(&format!("RESULT: 200000 full-verification mutations, zero differences; 400 interleaved positive controls; elapsed={:?}",start.elapsed()));
}
