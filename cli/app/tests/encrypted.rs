#![cfg(unix)]

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

const GOOD: &str = "kQ7#vX2m!R\n";

fn run(home: &Path, argv: &[&str], input: Option<&str>) -> (String, String, i32) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_basalt"))
        .args(argv)
        .env("HOME", home)
        .env_remove("BASALT_KEY")
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Some(text) = input {
        child
            .stdin
            .take()
            .unwrap()
            .write_all(text.as_bytes())
            .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (
        text(out.stdout),
        text(out.stderr),
        out.status.code().unwrap(),
    )
}

#[test]
fn an_encrypted_key_signs_imports_and_decrypts() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("basalt-encrypted-{}", std::process::id()));
    std::fs::remove_dir_all(&dir).ok();
    let home = dir.join("home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    let key = dir.join("k.pem");
    let key_text = key.to_str().unwrap();
    assert_eq!(
        run(&home, &["--local", "keygen", "--key", key_text], None).2,
        0
    );
    let plain = std::fs::read(&key).unwrap();
    let sign = [
        "--local",
        "sign",
        "--key",
        key_text,
        "--request",
        "1",
        "--expires",
        "100",
        "--sponsor",
        "11111111111111111111111111111112",
        "--recipient",
        "11111111111111111111111111111113",
        "--amount",
        "5",
    ];
    let encrypt = ["--local", "encrypt", "--key", key_text, "--password-stdin"];
    let refused = run(&home, &encrypt, Some("Basalt26!\n"));
    assert_eq!(
        (refused.1.as_str(), refused.2),
        (
            "Error. This password is weak: common words are guessed first.\n",
            2
        )
    );
    assert_eq!(run(&home, &encrypt, Some(GOOD)).2, 0);
    let sealed = std::fs::read(&key).unwrap();
    assert!(sealed.starts_with(b"-----BEGIN BASALT ENCRYPTED WALLET-----\n"));
    let again = run(&home, &encrypt, Some(GOOD));
    assert_eq!(again.1, "Error. This wallet key is already encrypted.\n");

    let with_stdin: Vec<&str> = sign.iter().copied().chain(["--password-stdin"]).collect();
    let signed = run(&home, &with_stdin, Some(GOOD));
    assert_eq!(signed.2, 0, "{}", signed.1);
    assert!(signed.0.contains("\"signature\": \""));
    for bad in [
        "a\u{7}Bc1!xyz\n".to_string(),
        "A1!".to_string() + &"x".repeat(1022),
    ] {
        let refused = run(&home, &with_stdin, Some(&bad));
        assert_eq!(refused.1, "Error. This password cannot be used.\n");
    }
    let wrong = run(&home, &with_stdin, Some("Wrong!pass1\n"));
    assert_eq!((wrong.1.as_str(), wrong.2), ("Error. Wrong password.\n", 2));
    let no_terminal = run(&home, &sign, None);
    assert_eq!(
        no_terminal.1,
        "Error. This wallet key is encrypted. Use a terminal, or pass --password-stdin.\n"
    );
    let asks = [
        "--local",
        "send",
        "11111111111111111111111111111113",
        "0.25",
        "--key",
        key_text,
        "--password-stdin",
    ];
    let asks = run(&home, &asks, Some(GOOD));
    assert_eq!(
        asks.1,
        "Error. Add --yes to run this command without a prompt.\n"
    );
    let address = run(&home, &["--local", "address", "--key", key_text], None);
    assert_eq!(address.2, 0);

    let import = ["--local", "import", key_text, "--password-stdin"];
    let imported = run(&home, &import, Some(GOOD));
    assert!(
        imported
            .0
            .starts_with("Wallet key  ~/.basalt/wallets/wallet-1.pem  imported   encrypted\n"),
        "{imported:?}"
    );
    let copy = home.join(".basalt/wallets/wallet-1.pem");
    assert_eq!(std::fs::read(&copy).unwrap(), sealed);

    let decrypt = ["--local", "decrypt", "--key", key_text, "--password-stdin"];
    let pending = dir.join(".k.pem.pending");
    std::fs::write(&pending, b"").unwrap();
    let interrupted = run(&home, &decrypt, Some(GOOD));
    assert!(interrupted.1.starts_with(
        "Error. An earlier change of this key file was interrupted. Check the two files, then remove the one you do not need:\n"
    ));
    std::fs::remove_file(&pending).unwrap();
    assert_eq!(std::fs::read(&key).unwrap(), sealed);
    assert_eq!(run(&home, &decrypt, Some(GOOD)).2, 0);
    assert_eq!(std::fs::read(&key).unwrap(), plain);
    assert!(!pending.exists());
    let not = run(&home, &decrypt, Some(GOOD));
    assert_eq!(not.1, "Error. This wallet key is not encrypted.\n");
    let crlf = String::from_utf8(plain.clone())
        .unwrap()
        .replace('\n', "\r\n");
    std::fs::write(&key, crlf.trim_end()).unwrap();
    assert_eq!(run(&home, &encrypt, Some(GOOD)).2, 0);
    assert_eq!(run(&home, &decrypt, Some(GOOD)).2, 0);
    assert_eq!(std::fs::read(&key).unwrap(), plain);
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn a_key_in_an_open_folder_or_a_damaged_labelled_key_is_refused() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("basalt-encrypt-refused-{}", std::process::id()));
    std::fs::remove_dir_all(&dir).ok();
    let home = dir.join("home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    let key = dir.join("k.pem");
    let key_text = key.to_str().unwrap();
    let encrypt = ["--local", "encrypt", "--key", key_text, "--password-stdin"];
    std::fs::write(
        &key,
        "-----BEGIN BASALT ENCRYPTED WALLET-----\nAAAA\n-----END BASALT ENCRYPTED WALLET-----\n",
    )
    .unwrap();
    std::fs::set_permissions(&key, std::fs::Permissions::from_mode(0o600)).unwrap();
    let damaged = run(&home, &encrypt, Some(GOOD));
    assert_eq!(
        (damaged.1.as_str(), damaged.2),
        (
            "Error. This wallet key file is damaged. Restore it from your copy.\n",
            2
        )
    );
    let decrypt = ["--local", "decrypt", "--key", key_text, "--password-stdin"];
    assert_eq!(
        run(&home, &decrypt, Some(GOOD)).1,
        "Error. This wallet key file is damaged. Restore it from your copy.\n"
    );
    std::fs::write(&key, "[1,2,3]").unwrap();
    let fee = run(&home, &decrypt, Some(GOOD)).1;
    assert!(fee.contains("not a Basalt wallet key"), "{fee}");
    std::fs::remove_file(&key).unwrap();
    assert_eq!(
        run(&home, &["--local", "keygen", "--key", key_text], None).2,
        0
    );
    let plain = std::fs::read(&key).unwrap();
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o777)).unwrap();
    let open = run(&home, &encrypt, Some(GOOD));
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    assert_ne!(open.2, 0);
    assert!(open.1.contains(&dir.display().to_string()), "{}", open.1);
    assert_eq!(std::fs::read(&key).unwrap(), plain);
    let second = dir.join("k2.pem");
    std::fs::hard_link(&key, &second).unwrap();
    assert_eq!(
        run(&home, &encrypt, Some(GOOD)).1,
        "Error. This wallet key file has a second name. Remove the copy you do not need, then encrypt.\n"
    );
    assert_eq!(std::fs::read(&key).unwrap(), plain);
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn password_stdin_misuse_is_refused() {
    let dir = std::env::temp_dir().join(format!("basalt-stdin-flag-{}", std::process::id()));
    std::fs::remove_dir_all(&dir).ok();
    std::fs::create_dir_all(&dir).unwrap();
    let key = dir.join("k.pem");
    let key_text = key.to_str().unwrap();
    let new = run(
        &dir,
        &["--local", "new", "--key", key_text, "--password-stdin"],
        Some(GOOD),
    );
    assert!(new
        .1
        .ends_with("\nError. --password-stdin needs --encrypt with new.\n"));
    assert!(new.2 != 0 && !key.exists());
    let attached = [
        "--local",
        "encrypt",
        "--key",
        key_text,
        "--password-stdin=s3cret!",
    ];
    let attached = run(&dir, &attached, None);
    assert!(attached
        .1
        .contains("--password-stdin takes no value: the password is read from standard input."));
    assert!(attached.2 != 0 && !attached.0.contains("s3cret") && !attached.1.contains("s3cret"));
    std::fs::remove_dir_all(&dir).ok();
}
