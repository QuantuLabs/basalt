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
    data.to_vec()
}

#[test]
fn public_key_refusals_match() {
    for entry in load("public_key_refusals") {
        let got = public_key(text(&entry, "pem").as_bytes()).unwrap_err();
        assert_eq!(got.to_string(), NOT_A_KEY, "{}", text(&entry, "name"));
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
        write_private(&path, text(&entry, "json").as_bytes());
        match read_fee_key(&path) {
            Ok(key) => {
                let pubkey = basalt_base::Pubkey(key.verifying_key().to_bytes());
                assert_eq!(pubkey.to_string(), text(&entry, "pubkey"));
                let signature = fee_signature(&key, b"basalt fee");
                assert_eq!(hex::encode(signature), text(&entry, "signature"));
            }
            Err(e) => {
                let expected = text(&entry, "error")
                    .replace("{path}", &path.display().to_string())
                    .replace("./basalt", "basalt");
                assert_eq!(e.to_string(), expected);
            }
        }
        fs::remove_file(&path).unwrap();
    }
    let created = create_fee_key().unwrap();
    write_private(&path, fee_key_json(&created).as_bytes());
    assert_eq!(read_fee_key(&path).unwrap(), created);
    #[cfg(unix)]
    {
        let link = dir.join("link.json");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(read_fee_key(&link).is_err());
    }
    assert!(read_fee_key(&dir).is_err());
    fs::remove_dir_all(dir).unwrap();
}

#[cfg(unix)]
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

const NOT_A_KEY: &str =
    "This is not a Basalt wallet key file. Expected the unencrypted PEM file written by basalt new.";

fn write_private(path: &Path, data: &[u8]) {
    fs::write(path, data).unwrap();
    set_mode(path, 0o600);
}

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    fs::set_permissions(path, std::os::unix::fs::PermissionsExt::from_mode(mode)).unwrap();
}

#[cfg(windows)]
fn set_mode(_path: &Path, _mode: u32) {}

fn der_of(pem: &str) -> Vec<u8> {
    let body: String = pem.lines().filter(|l| !l.starts_with("-----")).collect();
    STANDARD.decode(body).unwrap()
}

fn pem_of(der: &[u8]) -> String {
    let body = STANDARD.encode(der);
    format!(
        "-----BEGIN PRIVATE KEY-----\n{}\n{}\n-----END PRIVATE KEY-----\n",
        &body[..64],
        &body[64..]
    )
}

#[test]
fn damaged_keys_are_refused() {
    let damaged = "This wallet key file is damaged: its public part does not match its secret part. Restore it from your copy.";
    let entry = &load("keys")[0];
    let pem = text(entry, "pem");
    assert_eq!(public_key(pem.as_bytes()).unwrap(), bytes32(entry, "key"));
    let der = der_of(&pem);
    for index in [20, 35, 52, 68, 83] {
        let mut changed = der.clone();
        changed[index] ^= 1;
        let error = public_key(pem_of(&changed).as_bytes()).unwrap_err();
        assert_eq!(error.to_string(), damaged, "byte {index}");
    }
}

#[test]
fn only_the_written_pem_is_accepted() {
    let entry = &load("keys")[0];
    let pem = text(entry, "pem");
    assert!(public_key(format!("\n {pem}\n\n").as_bytes()).is_ok());
    let cases = [
        format!("{pem}{pem}").into_bytes(),
        pem.replace("PRIVATE KEY", "ENCRYPTED PRIVATE KEY")
            .into_bytes(),
        der_of(&pem),
        format!("{pem}{}", " ".repeat(4096)).into_bytes(),
        format!("junk\n{pem}").into_bytes(),
    ];
    for case in &cases {
        assert_eq!(public_key(case).unwrap_err().to_string(), NOT_A_KEY);
    }
    let dir = scratch("format");
    let path = dir.join("big.pem");
    write_private(&path, &cases[3]);
    assert_eq!(read_key(&path).unwrap_err().to_string(), NOT_A_KEY);
    fs::remove_dir_all(dir).unwrap();
}

#[cfg(unix)]
#[test]
fn key_files_open_to_others_are_refused() {
    let dir = scratch("modes");
    let wallet = dir.join("key.pem");
    create_key(&wallet).unwrap();
    let fees = dir.join("fees.json");
    write_private(&fees, fee_key_json(&create_fee_key().unwrap()).as_bytes());
    for mode in [0o640, 0o604, 0o620, 0o602] {
        for path in [&wallet, &fees] {
            set_mode(path, mode);
            let refused = format!(
                "The key file {0} must be closed to other users. Fix it with: chmod 600 {0}",
                path.display()
            );
            let error = if path == &wallet {
                read_key(path).map(|_| ()).unwrap_err()
            } else {
                read_fee_key(path).map(|_| ()).unwrap_err()
            };
            assert_eq!(error.to_string(), refused);
        }
    }
    set_mode(&wallet, 0o400);
    assert!(read_key(&wallet).is_ok());
    let blocked = wallet.join("sub");
    assert!(private_directory(&blocked, false).is_err());
    assert!(private_directory(&blocked, true).is_err());
    let made = dir.join("made");
    private_directory(&made, true).unwrap();
    let mode = fs::metadata(&made).unwrap();
    assert_eq!(
        std::os::unix::fs::PermissionsExt::mode(&mode.permissions()) & 0o777,
        0o700
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_write_removes_only_its_own_staging_file() {
    let dir = scratch("stale");
    let old = dir.join(".tmp0123456789abcdef");
    write_private(&old, b"x");
    let past = std::time::SystemTime::now() - std::time::Duration::from_secs(120);
    fs::File::options()
        .write(true)
        .open(&old)
        .unwrap()
        .set_modified(past)
        .unwrap();
    save_key(&dir.join("fees.json"), b"[]").unwrap();
    let mut names: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    names.sort();
    assert_eq!(names, [".tmp0123456789abcdef", "fees.json"]);
    fs::remove_dir_all(dir).unwrap();
}

#[cfg(unix)]
#[test]
fn key_folders_open_to_others_or_linked_are_refused() {
    let dir = scratch("folder");
    let folder = dir.join("keys");
    fs::create_dir(&folder).unwrap();
    set_mode(&folder, 0o755);
    assert!(key_folder(&folder).is_ok());
    set_mode(&folder, 0o777);
    assert_eq!(
        key_folder(&folder).unwrap_err().to_string(),
        format!(
            "{0} must be a folder you own that other users cannot change. Fix it with: chmod go-w {0}",
            folder.display()
        )
    );
    set_mode(&folder, 0o700);
    let link = dir.join("link");
    std::os::unix::fs::symlink(&folder, &link).unwrap();
    assert!(key_folder(&link).is_err());
    fs::remove_dir_all(dir).unwrap();
}

#[cfg(windows)]
#[test]
fn new_keys_are_readable_by_their_owner_only() {
    let dir = scratch("acl");
    let wallet = dir.join("key.pem");
    create_key(&wallet).unwrap();
    let user = std::process::Command::new("whoami").output().unwrap();
    let user = String::from_utf8_lossy(&user.stdout).trim().to_lowercase();
    let listed = std::process::Command::new("icacls")
        .arg(&wallet)
        .output()
        .unwrap();
    let listed = String::from_utf8_lossy(&listed.stdout).to_lowercase();
    assert!(listed.contains(&user), "{listed}");
    assert!(
        !listed.contains("builtin\\users") && !listed.contains("everyone"),
        "{listed}"
    );
    fs::remove_dir_all(dir).unwrap();
}
