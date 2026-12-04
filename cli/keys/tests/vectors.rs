use basalt_keys::*;
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use fips205::slh_dsa_sha2_128s::PrivateKey;
use fips205::traits::{SerDes, Signer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};

fn load(name: &str) -> Vec<Value> {
    let path = format!("{}/tests/vectors/{name}.json", env!("CARGO_MANIFEST_DIR"));
    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

fn text(v: &Value, k: &str) -> String {
    v[k].as_str().unwrap().to_string()
}

fn bytes32(v: &Value, k: &str) -> [u8; 32] {
    hex::decode(text(v, k)).unwrap().try_into().unwrap()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("basalt-keys-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn secret(pem: &str) -> PrivateKey {
    let der = pem
        .lines()
        .filter(|l| !l.starts_with("-----"))
        .collect::<String>();
    let der = STANDARD.decode(der).unwrap();
    PrivateKey::try_from_bytes(der[20..].try_into().unwrap()).unwrap()
}

#[test]
fn openssl_keys_give_the_same_key_and_vault() {
    let keys = load("keys");
    assert_eq!(keys.len(), 20);
    for entry in &keys {
        let pem = text(entry, "pem");
        let key = public_key(pem.as_bytes()).unwrap();
        assert_eq!(key, bytes32(entry, "key"));
        let demo = vault_address(&key, &DEMO_DOMAIN, &DEMO_PROGRAM).unwrap();
        assert_eq!(demo.to_string(), text(entry, "demo_vault"));
        let vault = vault_address(&key, &bytes32(entry, "domain"), &bytes32(entry, "program"));
        assert_eq!(vault.unwrap().to_string(), text(entry, "vault"));
        assert_eq!(text(entry, "mode"), "0o600");
        let secret = secret(&pem).into_bytes();
        assert_eq!(String::from_utf8(private_pem_of(&secret)).unwrap(), pem);
    }
}

fn private_pem_of(secret: &[u8; 64]) -> Vec<u8> {
    let dir = scratch("pem");
    let path = dir.join("k.pem");
    let mut der = vec![0x30, 0x52, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09];
    der.extend_from_slice(&[
        0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x14, 0x04, 0x40,
    ]);
    der.extend_from_slice(secret);
    let body = STANDARD.encode(der);
    let pem = format!(
        "-----BEGIN PRIVATE KEY-----\n{}\n{}\n-----END PRIVATE KEY-----\n",
        &body[..64],
        &body[64..]
    );
    save_key(&path, pem.as_bytes()).unwrap();
    let data = read_key(&path).unwrap();
    fs::remove_dir_all(dir).unwrap();
    data
}

#[test]
fn public_key_refusals_match() {
    for entry in load("public_key_refusals") {
        let got = public_key(text(&entry, "pem").as_bytes()).unwrap_err();
        assert_eq!(
            got.to_string(),
            text(&entry, "error"),
            "{}",
            text(&entry, "name")
        );
    }
}

#[test]
fn request_digests_and_refusals_match() {
    let requests = load("requests");
    for entry in &requests {
        let key = bytes32(entry, "key");
        let message = hex::decode(text(entry, "message")).unwrap();
        match request_digest(&key, &message) {
            Ok(digest) => assert_eq!(hex::encode(digest), text(entry, "digest")),
            Err(e) => assert_eq!(e.to_string(), text(entry, "error")),
        }
    }
    assert!(requests.len() > 80);
}

#[test]
fn signatures_cross_check_with_openssl() {
    let keys = load("keys");
    for (entry, key_entry) in load("signatures").iter().zip(&keys) {
        let pem = text(key_entry, "pem");
        let key = bytes32(key_entry, "key");
        let message = hex::decode(text(entry, "message")).unwrap();
        let digest = bytes32(entry, "digest");
        let theirs = STANDARD.decode(text(entry, "signature")).unwrap();
        check_signature(&key, &digest, &theirs).unwrap();
        let (ours_digest, ours) = sign_request(pem.as_bytes(), &key, &message).unwrap();
        assert_eq!(ours_digest, digest);
        assert_eq!(ours.len(), SIGNATURE_BYTES);
        let deterministic = secret(&pem)
            .try_sign(&digest, WALLET_CONTEXT.as_bytes(), false)
            .unwrap();
        assert_eq!(
            hex::encode(Sha256::digest(deterministic)),
            text(entry, "deterministic_sha256")
        );
        let mut changed = theirs.clone();
        changed[100] ^= 1;
        assert!(check_signature(&key, &digest, &changed).is_err());
    }
}

#[test]
fn fee_keys_match() {
    let dir = scratch("fees");
    let path = dir.join("fees.json");
    for entry in load("fees") {
        fs::write(&path, text(&entry, "json")).unwrap();
        match read_fee_key(&path) {
            Ok(key) => {
                let pubkey = basalt_base::Pubkey(key.verifying_key().to_bytes());
                assert_eq!(pubkey.to_string(), text(&entry, "pubkey"));
                let signature = fee_signature(&key, b"basalt fee");
                assert_eq!(hex::encode(signature), text(&entry, "signature"));
            }
            Err(e) => {
                let expected = text(&entry, "error").replace("{path}", &path.display().to_string());
                assert_eq!(e.to_string(), expected);
            }
        }
        fs::remove_file(&path).unwrap();
    }
    let link = dir.join("link.json");
    let created = create_fee_key().unwrap();
    fs::write(&path, fee_key_json(&created)).unwrap();
    assert_eq!(read_fee_key(&path).unwrap(), created);
    std::os::unix::fs::symlink(&path, &link).unwrap();
    assert!(read_fee_key(&link).is_err());
    assert!(read_fee_key(&dir).is_err());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn key_files_follow_the_python_rules() {
    let dir = scratch("files");
    let path = dir.join("key.pem");
    let key = create_key(&path).unwrap();
    let mode = fs::metadata(&path).unwrap();
    assert_eq!(
        std::os::unix::fs::PermissionsExt::mode(&mode.permissions()) & 0o777,
        0o600
    );
    let pem = read_key(&path).unwrap();
    assert_eq!(public_key(&pem).unwrap(), key);
    assert_eq!(pem.len(), 168);
    let exists = format!(
        "A file already exists at {}. Choose another path with --key.",
        path.display()
    );
    assert_eq!(create_key(&path).unwrap_err().to_string(), exists);
    let saved = format!(
        "A file already exists at {}. Choose a new path.",
        path.display()
    );
    assert_eq!(save_key(&path, b"x").unwrap_err().to_string(), saved);
    let link = dir.join("link.pem");
    std::os::unix::fs::symlink(dir.join("missing"), &link).unwrap();
    assert!(save_key(&link, b"x").is_err());
    assert!(!dir.join("missing").exists());
    let to_key = dir.join("to_key.pem");
    std::os::unix::fs::symlink(&path, &to_key).unwrap();
    assert!(read_key(&to_key).is_err());
    assert_eq!(
        read_key(&dir).unwrap_err().to_string(),
        "key must be a regular file"
    );
    assert_eq!(
        save_key(Path::new("sub/"), b"x").unwrap_err().to_string(),
        "expected a key filename"
    );
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 3);

    let private = dir.join("private");
    private_directory(&private, false).unwrap();
    assert!(!private.exists());
    private_directory(&private, true).unwrap();
    private_directory(&private, true).unwrap();
    fs::set_permissions(
        &private,
        std::os::unix::fs::PermissionsExt::from_mode(0o755),
    )
    .unwrap();
    let refused = format!(
        "{} must be a private directory you own with mode 0700.",
        private.display()
    );
    assert_eq!(
        private_directory(&private, false).unwrap_err().to_string(),
        refused
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn export_for_openssl() {
    let Ok(out) = std::env::var("CLIKEY_EXPORT") else {
        return;
    };
    let mut index = Vec::new();
    for (i, entry) in load("signatures").iter().enumerate() {
        let path = Path::new(&out).join(format!("rust{i}.pem"));
        let key = create_key(&path).unwrap();
        let pem = read_key(&path).unwrap();
        let message = hex::decode(text(entry, "message")).unwrap();
        let request = rebind(&message, &key);
        let started = std::time::Instant::now();
        let (digest, signature) = sign_request(&pem, &key, &request).unwrap();
        let elapsed = started.elapsed().as_millis();
        fs::write(Path::new(&out).join(format!("rust{i}.sig")), &signature).unwrap();
        index.push(serde_json::json!({"pem": path, "key": hex::encode(key),
            "vault": vault_address(&key, &DEMO_DOMAIN, &DEMO_PROGRAM).unwrap().to_string(),
            "digest": hex::encode(digest), "sign_ms": elapsed}));
    }
    fs::write(
        Path::new(&out).join("index.json"),
        serde_json::to_string(&index).unwrap(),
    )
    .unwrap();
}

fn rebind(message: &[u8], key: &[u8; 32]) -> Vec<u8> {
    let tag = [
        &b"Basalt/withdraw/2"[..],
        b"Basalt/plan/2",
        b"Basalt/execute/2",
    ]
    .into_iter()
    .find(|t| message.starts_with(t))
    .unwrap()
    .len();
    let mut out = message.to_vec();
    let (domain, program) = (&message[tag..tag + 32], &message[tag + 32..tag + 64]);
    let vault = vault_address(key, domain, program).unwrap();
    out[tag + 64..tag + 96].copy_from_slice(&vault.0);
    out[tag + 96..tag + 128].copy_from_slice(key);
    out
}
