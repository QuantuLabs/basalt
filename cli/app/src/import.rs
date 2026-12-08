//! Brings back a wallet key and a fee key from backup copies.

use crate::session::tilde;
use crate::{refuse, Fail};
use basalt_base::shown_path;
use basalt_keys::{public_key, read_backup, read_fee_key, read_key, save_key, vault_address};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use zeroize::Zeroizing;

/// A key read from a file: the bytes to write and the public key that names it.
pub struct Key {
    pub wallet: bool,
    data: Zeroizing<Vec<u8>>,
    public: [u8; 32],
}

/// A typed or dragged path without its quotes, escapes and leading `~/`; refused when the typed and unescaped spellings name two different files.
pub fn clean_path(text: &str, windows: bool) -> Result<PathBuf, Fail> {
    let text = text.trim();
    let quoted = text.len() >= 2
        && (text.starts_with('"') && text.ends_with('"')
            || text.starts_with('\'') && text.ends_with('\''));
    let text = if quoted {
        &text[1..text.len() - 1]
    } else {
        text
    };
    let typed = crate::expand(text);
    if windows || quoted {
        return Ok(typed);
    }
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => out.extend(chars.next()),
            c => out.push(c),
        }
    }
    let unescaped = crate::expand(&out);
    if !typed.exists() {
        return Ok(unescaped);
    }
    match (typed.canonicalize(), unescaped.canonicalize()) {
        (Ok(a), Ok(b)) if a != b => refuse(format!(
            "Both {} and {} exist. Put the path of the one to import in quotes.",
            shown_path(&typed),
            shown_path(&unescaped)
        )),
        _ => Ok(typed),
    }
}

fn not_a_key(path: &Path) -> Fail {
    Fail::from(basalt_base::Error::Refused(format!(
        "{} is not a Basalt wallet key or a fee key.",
        shown_path(path)
    )))
}

/// The key in a file, its kind found from the content.
pub fn read(path: &Path) -> Result<Key, Fail> {
    let data = read_backup(path).map_err(|e| {
        if e.to_string() == basalt_keys::DAMAGED {
            Fail::from(e)
        } else {
            not_a_key(path)
        }
    })?;
    if basalt_keys::is_encrypted(&data) {
        let public = public_key(&data)?;
        return Ok(Key {
            wallet: true,
            data,
            public,
        });
    }
    if let Ok(public) = public_key(&data) {
        return Ok(Key {
            wallet: true,
            data,
            public,
        });
    }
    let key = std::str::from_utf8(&data)
        .ok()
        .and_then(basalt_keys::fee_key_from_json)
        .ok_or_else(|| not_a_key(path))?;
    Ok(Key {
        wallet: false,
        data: Zeroizing::new(basalt_keys::fee_key_json(&key).as_bytes().to_vec()),
        public: key.verifying_key().to_bytes(),
    })
}

/// The keys named by these paths: files, or backup folders holding `fees.json` and one wallet key, directly or in `wallets/`.
pub fn sources(paths: &[PathBuf]) -> Result<(Option<Key>, Option<Key>), Fail> {
    let mut files = Vec::new();
    for path in paths {
        if std::fs::symlink_metadata(path).is_ok_and(|info| info.is_dir()) {
            let wallets = path.join("wallets");
            let linked = std::fs::symlink_metadata(&wallets).is_ok_and(|info| !info.is_dir());
            let mut keys: Vec<PathBuf> = [path.clone()]
                .into_iter()
                .chain((!linked).then_some(wallets))
                .flat_map(|folder| crate::session::wallet_list(&folder))
                .filter(|file| match read(file) {
                    Ok(key) => key.wallet,
                    Err(fail) => [basalt_keys::DAMAGED, basalt_keys::NEWER].contains(&&*fail.text),
                })
                .collect();
            if keys.len() > 1 {
                return refuse(format!(
                    "{} holds several wallet keys. Pass the one key file to import.",
                    shown_path(path)
                ));
            }
            let fees = path.join("fees.json");
            if fees.exists() {
                keys.push(fees);
            }
            if keys.is_empty() {
                return refuse(format!(
                    "{} holds no backup: no fees.json and no wallet key file such as key.pem or wallets/wallet-1.pem.",
                    shown_path(path)
                ));
            }
            files.extend(keys);
        } else if std::fs::symlink_metadata(path).is_err() {
            return refuse(format!("Nothing is at {}.", shown_path(path)));
        } else {
            files.push(path.clone());
        }
    }
    let (mut wallet, mut fee) = (None, None);
    for file in &files {
        let key = read(file)?;
        let slot = if key.wallet { &mut wallet } else { &mut fee };
        if slot.is_some() {
            let kind = if key.wallet { "wallet" } else { "fee" };
            return refuse(format!(
                "Give one {kind} key, not two: {} is a second one.",
                shown_path(file)
            ));
        }
        *slot = Some(key);
    }
    Ok((wallet, fee))
}

/// Whether the key is already at its destination; refuses another file there.
fn already_here(key: &Key, dest: &Path) -> Result<bool, Fail> {
    if std::fs::symlink_metadata(dest).is_err() {
        return Ok(false);
    }
    match read(dest) {
        Ok(found) if found.wallet == key.wallet && found.public == key.public => {
            let live = if key.wallet {
                read_key(dest).map(drop)
            } else {
                read_fee_key(dest).map(drop)
            };
            live.map_err(|e| about(dest, "read", e))?;
            let folder = folder_of(dest);
            basalt_keys::key_folder(folder).map_err(|e| about(folder, "use", e))?;
            Ok(true)
        }
        _ => refuse(format!(
            "{} already holds another key. Move it away first, then import again.",
            tilde(dest)
        )),
    }
}

/// The error as it is when it names the path, else `Could not <verb> <path>: <error>`.
fn about(path: &Path, verb: &str, error: basalt_base::Error) -> Fail {
    let text = error.to_string();
    if text.contains(&shown_path(path)) {
        Fail::from(error)
    } else {
        Fail::from(basalt_base::Error::Refused(format!(
            "Could not {verb} {}: {text}",
            tilde(path)
        )))
    }
}

/// The folder a destination file is in.
fn folder_of(dest: &Path) -> &Path {
    match dest.parent() {
        Some(folder) if !folder.as_os_str().is_empty() => folder,
        _ => Path::new("."),
    }
}

/// Writes the key at its destination and reads it back.
fn write(key: &Key, dest: &Path) -> Result<(), Fail> {
    let folder = folder_of(dest);
    if std::fs::symlink_metadata(folder).is_err() {
        basalt_keys::private_directory(folder, true).map_err(|e| about(folder, "create", e))?;
    }
    basalt_keys::key_folder(folder).map_err(|e| about(folder, "use", e))?;
    save_key(dest, &key.data).map_err(|e| about(dest, "write", e))?;
    same_bytes(key, &read_key(dest)?)?;
    match read(dest) {
        Ok(found) if found.wallet == key.wallet && found.public == key.public => Ok(()),
        _ => refuse(format!(
            "The copy at {} does not match its source. Delete it and import again.",
            tilde(dest)
        )),
    }
}

/// Refuses a written wallet key file whose bytes differ from its source.
fn same_bytes(key: &Key, written: &[u8]) -> Result<(), Fail> {
    if key.wallet && written != key.data.as_slice() {
        return refuse("The imported key file does not match its source. Check it before use.");
    }
    Ok(())
}

/// Copies the keys to the paths the client reads them from, never replacing a file.
pub fn import(
    paths: &[PathBuf],
    key_path: &Path,
    fee_path: &Path,
    profile: &basalt_net::Profile,
) -> Result<Value, Fail> {
    import_in(
        paths,
        key_path,
        fee_path,
        profile,
        &crate::session::wallets_folder(),
    )
}

/// As `import`, with `folder` as the wallets folder.
fn import_in(
    paths: &[PathBuf],
    key_path: &Path,
    fee_path: &Path,
    profile: &basalt_net::Profile,
    folder: &Path,
) -> Result<Value, Fail> {
    let (wallet, fee) = sources(paths)?;
    let folder = crate::absolute(folder);
    let key_path_abs = crate::absolute(key_path);
    let found = wallet
        .as_ref()
        .filter(|_| {
            key_path_abs
                .parent()
                .is_some_and(|p| crate::same_entry(p, &folder))
        })
        .and_then(|key| {
            crate::session::wallet_list(&folder)
                .into_iter()
                .find(|other| read(other).is_ok_and(|o| o.wallet && o.public == key.public))
        });
    let key_path = found.as_deref().unwrap_or(key_path);
    let parts = [(wallet, key_path), (fee, fee_path)];
    let mut here = [false; 2];
    for (at, (key, dest)) in parts.iter().enumerate() {
        if let Some(key) = key {
            here[at] = already_here(key, dest)?;
        }
    }
    if let (Some(key), false) = (&parts[0].0, here[0]) {
        if basalt_keys::is_encrypted(&key.data) {
            match crate::password::open(&key.data, "Password of this key > ")? {
                crate::password::Opened::Key(_) => {}
                crate::password::Opened::Cancelled => return refuse("Cancelled."),
                crate::password::Opened::Wrong => {
                    return refuse("Wrong password. Nothing was imported.")
                }
            }
        }
    }
    let width = tilde(key_path).len().max(tilde(fee_path).len());
    for (at, (key, dest)) in parts.iter().enumerate() {
        let Some(key) = key else { continue };
        let done = if here[at] {
            "is already here"
        } else {
            write(key, dest)?;
            "imported"
        };
        let name = if at == 0 { "Wallet key" } else { "Fee key" };
        let sealed = sealed_mark(key, dest);
        println!("{name:<12}{:<width$}  {done}{sealed}", tilde(dest));
    }
    let mut out = serde_json::Map::new();
    println!();
    if let Ok(data) = read_key(key_path) {
        let address = vault_address(&public_key(&data)?, &profile.domain, &profile.program.0)?;
        println!("Wallet address {address}");
        out.insert("wallet".into(), json!(address.to_string()));
    }
    if let Ok(key) = read_fee_key(fee_path) {
        let address = crate::commands::fee_pubkey(&key);
        println!("Fee address {address} pays for your sends.");
        out.insert("fee_address".into(), json!(address.to_string()));
    }
    if std::fs::symlink_metadata(key_path).is_err() {
        println!(
            "\nNo wallet key at {}. It spends from your wallet: import it to send.",
            tilde(key_path)
        );
    }
    if std::fs::symlink_metadata(fee_path).is_err() {
        println!("\n{}", missing_fee(fee_path));
    }
    Ok(Value::Object(out))
}

/// `   encrypted` when the wallet key file in place is encrypted.
fn sealed_mark(key: &Key, dest: &Path) -> &'static str {
    if key.wallet && read_key(dest).is_ok_and(|d| basalt_keys::is_encrypted(&d)) {
        "   encrypted"
    } else {
        ""
    }
}

/// What a missing fee key means and what happens at the next send.
pub fn missing_fee(fee_path: &Path) -> String {
    crate::fit(&format!(
        "No fee key at {}. It pays the fees of your sends and returns a deposit from an interrupted send. Your next send creates a new one; a deposit paid by the old fee key returns only with that key.",
        tilde(fee_path)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Dir(PathBuf);
    impl Drop for Dir {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.0).ok();
        }
    }

    fn dir(name: &str) -> Dir {
        let path =
            std::env::temp_dir().join(format!("basalt-import-{name}-{}", std::process::id()));
        std::fs::remove_dir_all(&path).ok();
        std::fs::create_dir_all(&path).unwrap();
        Dir(path)
    }

    fn fee_json() -> Zeroizing<String> {
        basalt_keys::fee_key_json(&basalt_keys::create_fee_key().unwrap())
    }

    fn put(path: &Path, data: &[u8]) {
        save_key(path, data).unwrap();
    }

    fn profile() -> basalt_net::Profile {
        basalt_net::local()
    }

    const PLAIN: &str = "-----BEGIN PRIVATE KEY-----\nMFICAQAwCwYJYIZIAWUDBAMUBECuHqX5Jio2cjYQxjCi2C1AHm0Yv4EbrCHY4/xA\nBBH1WwbEEo0eLXZmYXuogtBE1K9sonufKOuv7hYeETYdqvom\n-----END PRIVATE KEY-----\n";
    const SEALED: &str = "-----BEGIN BASALT ENCRYPTED WALLET-----\nQkFTQUxUS0YBAQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGxBKN\nHi12ZmF7qILQRNSvbKJ7nyjrr+4WHhE2Har6JvGe9PBm10W7BoRwJQ0388s9Tfn/\nJKT/L0A9NZy7zlpZOTNT+HPvAtihlklBcGUKtLmolvaGo9hw4VloBCq2w6rhHpkA\na09HY4Qo+16sPX50\n-----END BASALT ENCRYPTED WALLET-----\n";

    #[test]
    fn the_result_line_follows_the_file_in_place() {
        let d = dir("mark");
        let (plain, sealed) = (d.0.join("plain.pem"), d.0.join("sealed.pem"));
        put(&plain, PLAIN.as_bytes());
        put(&sealed, SEALED.as_bytes());
        let (from_plain, from_sealed) = (read(&plain).unwrap(), read(&sealed).unwrap());
        assert_eq!(from_plain.public, from_sealed.public);
        assert!(already_here(&from_plain, &sealed).unwrap());
        assert_eq!(sealed_mark(&from_plain, &sealed), "   encrypted");
        assert!(already_here(&from_sealed, &plain).unwrap());
        assert_eq!(sealed_mark(&from_sealed, &plain), "");
    }

    #[test]
    fn an_encrypted_label_is_read_as_a_wallet_key_only() {
        let d = dir("label");
        let damaged = SEALED.replace("Qk", "Rk");
        put(&d.0.join("key.pem"), damaged.as_bytes());
        put(&d.0.join("fees.json"), fee_json().as_bytes());
        assert_eq!(
            read(&d.0.join("key.pem")).err().unwrap().text,
            basalt_keys::DAMAGED
        );
        let folder = sources(std::slice::from_ref(&d.0)).err().unwrap();
        assert_eq!(folder.text, basalt_keys::DAMAGED);
        let long = format!("{SEALED}{}", "\n".repeat(4096));
        put(&d.0.join("long.pem"), long.as_bytes());
        assert_eq!(
            read(&d.0.join("long.pem")).err().unwrap().text,
            basalt_keys::DAMAGED
        );
    }

    #[test]
    fn paths_typed_or_dragged() {
        let home = crate::expand("~");
        assert_eq!(
            clean_path("'/a b/k.pem'", false).unwrap(),
            PathBuf::from("/a b/k.pem")
        );
        assert_eq!(
            clean_path(" \"/a b/k.pem\" ", false).unwrap(),
            PathBuf::from("/a b/k.pem")
        );
        assert_eq!(
            clean_path("/a\\ b/k.pem", false).unwrap(),
            PathBuf::from("/a b/k.pem")
        );
        assert_eq!(
            clean_path("~/x/key.pem", false).unwrap(),
            home.join("x/key.pem")
        );
        assert_eq!(
            clean_path("\"C:\\Backup\\My keys\"", true).unwrap(),
            PathBuf::from("C:\\Backup\\My keys")
        );
        assert_eq!(
            clean_path("C:\\Backup\\keys", true).unwrap(),
            PathBuf::from("C:\\Backup\\keys")
        );
    }

    #[test]
    fn kind_found_from_content() {
        let d = dir("kind");
        basalt_keys::create_key(&d.0.join("fees.json.bak")).unwrap();
        put(&d.0.join("key.pem.bak"), fee_json().as_bytes());
        put(&d.0.join("notes"), b"hello");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let open = std::fs::Permissions::from_mode(0o644);
            std::fs::set_permissions(d.0.join("fees.json.bak"), open).unwrap();
        }
        assert!(read(&d.0.join("fees.json.bak")).unwrap().wallet);
        assert!(!read(&d.0.join("key.pem.bak")).unwrap().wallet);
        let e = read(&d.0.join("notes")).err().unwrap();
        assert!(
            e.text
                .ends_with("notes is not a Basalt wallet key or a fee key."),
            "{}",
            e.text
        );
    }

    #[test]
    fn folder_imported_then_already_here() {
        let (src, home) = (dir("src"), dir("home"));
        basalt_keys::create_key(&src.0.join("key.pem")).unwrap();
        put(&src.0.join("fees.json"), fee_json().as_bytes());
        let (key, fees) = (home.0.join("key.pem"), home.0.join("fees.json"));
        let out = import(std::slice::from_ref(&src.0), &key, &fees, &profile()).unwrap();
        assert!(out["wallet"].is_string() && out["fee_address"].is_string());
        assert_eq!(
            std::fs::read(&key).unwrap(),
            std::fs::read(src.0.join("key.pem")).unwrap()
        );
        assert!(src.0.join("key.pem").exists() && src.0.join("fees.json").exists());
        assert_eq!(
            import(std::slice::from_ref(&src.0), &key, &fees, &profile()).unwrap(),
            out
        );
    }

    #[test]
    fn a_written_wallet_key_differing_from_its_source_is_refused() {
        let src = dir("bytes");
        let path = src.0.join("key.pem");
        basalt_keys::create_key(&path).unwrap();
        let key = read(&path).unwrap();
        assert!(same_bytes(&key, &key.data).is_ok());
        let fail = same_bytes(&key, b"other").unwrap_err();
        assert_eq!(
            fail.text,
            "The imported key file does not match its source. Check it before use."
        );
    }

    #[test]
    fn backup_folder_wallet_keys() {
        let src = dir("bsrc");
        let wallets = src.0.join("wallets");
        std::fs::create_dir(&wallets).unwrap();
        let e = sources(std::slice::from_ref(&src.0)).err().unwrap();
        assert!(e.text.ends_with(
            "holds no backup: no fees.json and no wallet key file such as key.pem or wallets/wallet-1.pem."
        ));
        basalt_keys::create_key(&wallets.join("wallet-1.pem")).unwrap();
        let (wallet, fee) = sources(std::slice::from_ref(&src.0)).unwrap();
        assert!(wallet.is_some() && fee.is_none());
        put(&src.0.join("fees.json"), fee_json().as_bytes());
        let (wallet, fee) = sources(std::slice::from_ref(&src.0)).unwrap();
        assert!(wallet.is_some() && fee.is_some());
        basalt_keys::create_key(&src.0.join("wallet-2.pem")).unwrap();
        let e = sources(std::slice::from_ref(&src.0)).err().unwrap();
        assert!(e
            .text
            .ends_with("holds several wallet keys. Pass the one key file to import."));
        std::fs::remove_dir_all(&wallets).unwrap();
        let (wallet, _) = sources(std::slice::from_ref(&src.0)).unwrap();
        assert!(wallet.is_some());
    }

    #[test]
    fn refusals_write_nothing() {
        let (src, home) = (dir("rsrc"), dir("rhome"));
        basalt_keys::create_key(&src.0.join("key.pem")).unwrap();
        put(&src.0.join("fees.json"), fee_json().as_bytes());
        put(&src.0.join("other.json"), fee_json().as_bytes());
        put(&src.0.join("notes"), b"hello");
        let (key, fees) = (home.0.join("key.pem"), home.0.join("fees.json"));
        put(&fees, fee_json().as_bytes());
        let e = import(std::slice::from_ref(&src.0), &key, &fees, &profile())
            .err()
            .unwrap();
        assert!(
            e.text.ends_with(
                "fees.json already holds another key. Move it away first, then import again."
            ),
            "{}",
            e.text
        );
        assert!(!key.exists());
        let two = [src.0.join("fees.json"), src.0.join("other.json")];
        let e = import(&two, &key, &fees, &profile()).err().unwrap();
        assert_eq!(
            e.text,
            format!(
                "Give one fee key, not two: {} is a second one.",
                src.0.join("other.json").display()
            )
        );
        let two = [src.0.clone(), src.0.join("key.pem")];
        let e = import(&two, &key, &fees, &profile()).err().unwrap();
        assert!(e.text.starts_with("Give one wallet key, not two: "));
        let e = import(
            &[src.0.join("key.pem"), src.0.join("notes")],
            &key,
            &fees,
            &profile(),
        );
        assert!(e
            .err()
            .unwrap()
            .text
            .contains("is not a Basalt wallet key or a fee key."));
        assert!(!key.exists());
    }

    #[cfg(unix)]
    #[test]
    fn an_existing_typed_path_is_taken_as_typed() {
        let d = dir("literal");
        let literal = d.0.join("Team\\A");
        std::fs::create_dir(&literal).unwrap();
        std::fs::create_dir(d.0.join("TeamA")).unwrap();
        let e = clean_path(&literal.display().to_string(), false).unwrap_err();
        assert_eq!(
            e.text,
            format!(
                "Both {} and {} exist. Put the path of the one to import in quotes.",
                literal.display(),
                d.0.join("TeamA").display()
            )
        );
        let quoted = format!("'{}'", literal.display());
        assert_eq!(clean_path(&quoted, false).unwrap(), literal);
        let alone = d.0.join("Solo\\C");
        std::fs::create_dir(&alone).unwrap();
        assert_eq!(
            clean_path(&alone.display().to_string(), false).unwrap(),
            alone
        );
        let other = d.0.join("Team\\B").display().to_string();
        assert_eq!(clean_path(&other, false).unwrap(), d.0.join("TeamB"));
    }

    #[test]
    fn typed_paths_are_shown_literally() {
        let path = Path::new("/tmp/a\u{1b}[2J\u{202e}b/key.pem");
        assert_eq!(shown_path(path), "/tmp/a?[2J?b/key.pem");
        let e = sources(&[path.to_path_buf()]).err().unwrap();
        assert_eq!(e.text, "Nothing is at /tmp/a?[2J?b/key.pem.");
    }

    #[cfg(unix)]
    #[test]
    fn a_folder_open_to_others_is_refused_and_named() {
        use std::os::unix::fs::PermissionsExt;
        let (src, home) = (dir("fsrc"), dir("fhome"));
        basalt_keys::create_key(&src.0.join("key.pem")).unwrap();
        std::fs::set_permissions(&home.0, std::fs::Permissions::from_mode(0o777)).unwrap();
        let (key, fees) = (home.0.join("key.pem"), home.0.join("fees.json"));
        let e = import(&[src.0.join("key.pem")], &key, &fees, &profile())
            .err()
            .unwrap();
        assert!(e.text.contains("chmod go-w"), "{}", e.text);
        assert!(!key.exists());
        std::fs::set_permissions(&home.0, std::fs::Permissions::from_mode(0o700)).unwrap();
        import(&[src.0.join("key.pem")], &key, &fees, &profile()).unwrap();
        std::fs::set_permissions(&home.0, std::fs::Permissions::from_mode(0o777)).unwrap();
        let e = import(&[src.0.join("key.pem")], &key, &fees, &profile())
            .err()
            .unwrap();
        assert!(e.text.contains("chmod go-w"), "{}", e.text);
    }

    #[test]
    fn only_wallet_keys_count_and_a_linked_wallets_folder_is_not_followed() {
        let (src, other) = (dir("lsrc"), dir("lother"));
        basalt_keys::create_key(&src.0.join("key.pem")).unwrap();
        put(&src.0.join("cert.pem"), b"not a key");
        put(&src.0.join("fees.json"), fee_json().as_bytes());
        let (wallet, fee) = sources(std::slice::from_ref(&src.0)).unwrap();
        assert!(wallet.is_some() && fee.is_some());
        basalt_keys::create_key(&other.0.join("wallet-1.pem")).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&other.0, src.0.join("wallets")).unwrap();
            assert!(sources(std::slice::from_ref(&src.0)).is_ok());
            let linked = other.0.join("linked");
            std::os::unix::fs::symlink(&src.0, &linked).unwrap();
            let refused = sources(&[linked]).err().unwrap().text;
            assert!(
                refused.ends_with("is not a Basalt wallet key or a fee key."),
                "{refused}"
            );
        }
    }

    #[test]
    fn a_wallet_key_already_in_the_wallets_folder_is_not_copied_again() {
        let (src, home) = (dir("wsrc"), dir("whome"));
        let wallets = home.0.join("wallets");
        basalt_keys::private_directory(&wallets, true).unwrap();
        let held = wallets.join("wallet-1.pem");
        basalt_keys::create_key(&held).unwrap();
        std::fs::copy(&held, src.0.join("key.pem")).unwrap();
        put(&src.0.join("fees.json"), fee_json().as_bytes());
        let (key, fees) = (wallets.join("wallet-2.pem"), home.0.join("fees.json"));
        let from = std::slice::from_ref(&src.0);
        let out = import_in(from, &key, &fees, &profile(), &wallets).unwrap();
        assert!(out["wallet"].is_string() && out["fee_address"].is_string());
        assert!(fees.exists() && !key.exists());
        assert_eq!(
            import_in(from, &key, &fees, &profile(), &wallets).unwrap(),
            out
        );
        assert!(!key.exists());
        assert_eq!(crate::session::wallet_list(&wallets), vec![held]);
    }

    #[test]
    fn one_key_only() {
        let (src, home) = (dir("osrc"), dir("ohome"));
        basalt_keys::create_key(&src.0.join("key.pem")).unwrap();
        let (key, fees) = (home.0.join("key.pem"), home.0.join("fees.json"));
        let out = import(&[src.0.join("key.pem")], &key, &fees, &profile()).unwrap();
        assert!(out["wallet"].is_string() && out.get("fee_address").is_none());
        assert!(key.exists() && !fees.exists());
    }
}
