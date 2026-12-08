//! Wallet key file, SLH-DSA-SHA2-128s request signing and the fee key.

use basalt_base::{shown_path, Error, Pubkey};
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use ed25519_dalek::{Signer as _, SigningKey};
use fips205::slh_dsa_sha2_128s::{PrivateKey, KG};
use fips205::traits::{KeyGen, SerDes, Signer};
use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use zeroize::Zeroizing;

/// Signature scheme name, as OpenSSL spells it.
pub const SCHEME: &str = "SLH-DSA-SHA2-128s";
/// Length of one wallet signature.
pub const SIGNATURE_BYTES: usize = 7856;
/// Context string bound into every wallet signature.
pub const WALLET_CONTEXT: &str = "Basalt/wallet/2";
/// DER SubjectPublicKeyInfo header for id-slh-dsa-sha2-128s and a 32-byte key.
pub const PUBLIC_KEY_HEADER: [u8; 18] = [
    0x30, 0x30, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x14, 0x03,
    0x21, 0x00,
];
/// First seed of every vault address.
pub const VAULT_SEED: &[u8] = b"quantu-keep-v1";
/// Domain used when none is given.
pub const DEMO_DOMAIN: [u8; 32] = [0x42; 32];
/// Program used when none is given.
pub const DEMO_PROGRAM: [u8; 32] = [0x60; 32];

const PRIVATE_KEY_HEADER: [u8; 18] = [
    0x30, 0x52, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
    0x03, 0x14,
];
const PEM_BEGIN: &str = "-----BEGIN PRIVATE KEY-----";
const PEM_END: &str = "-----END PRIVATE KEY-----";
const KEY_FILE_BYTES: usize = 4096;
const NOT_A_KEY: &str =
    "This is not a Basalt wallet key file. Expected the unencrypted PEM file written by basalt new.";

fn invalid(text: impl Into<String>) -> Error {
    Error::Invalid(text.into())
}

fn os(error: std::io::Error) -> Error {
    invalid(error.to_string())
}

/// N bytes from the OS random source.
pub fn random<const N: usize>() -> Result<Zeroizing<[u8; N]>, Error> {
    let mut bytes = Zeroizing::new([0u8; N]);
    getrandom::getrandom(bytes.as_mut()).map_err(|e| invalid(e.to_string()))?;
    Ok(bytes)
}

fn private_bytes(pem: &[u8]) -> Result<Zeroizing<[u8; 64]>, Error> {
    let failed = || invalid(NOT_A_KEY);
    if pem.len() > KEY_FILE_BYTES || is_encrypted(pem) {
        return Err(failed());
    }
    let text = std::str::from_utf8(pem).map_err(|_| failed())?.trim();
    let body = text.strip_prefix(PEM_BEGIN).ok_or_else(failed)?;
    let body = body.strip_suffix(PEM_END).ok_or_else(failed)?;
    let body: Zeroizing<String> = Zeroizing::new(body.split_whitespace().collect());
    let der = Zeroizing::new(STANDARD.decode(body.as_bytes()).map_err(|_| failed())?);
    if der.len() != 84 || der[..18] != PRIVATE_KEY_HEADER || der[18..20] != [0x04, 0x40] {
        return Err(failed());
    }
    let mut key = Zeroizing::new([0u8; 64]);
    key.copy_from_slice(&der[20..]);
    Ok(key)
}

/// Private key of a wallet key PEM, refused unless its public half matches its secret half.
fn private_key(pem: &[u8]) -> Result<PrivateKey, Error> {
    let bytes = private_bytes(pem)?;
    PrivateKey::try_from_bytes(*bytes).map_err(|_| {
        invalid("This wallet key file is damaged: its public part does not match its secret part. Restore it from your copy.")
    })
}

/// PKCS#8 PEM of a private key, byte for byte as OpenSSL writes it.
fn private_pem(key: &[u8; 64]) -> Zeroizing<Vec<u8>> {
    let mut der = Zeroizing::new(PRIVATE_KEY_HEADER.to_vec());
    der.extend_from_slice(&[0x04, 0x40]);
    der.extend_from_slice(key);
    let body = Zeroizing::new(STANDARD.encode(&*der));
    let mut pem = Zeroizing::new(Vec::with_capacity(168));
    pem.extend_from_slice(PEM_BEGIN.as_bytes());
    pem.push(b'\n');
    for line in body.as_bytes().chunks(64) {
        pem.extend_from_slice(line);
        pem.push(b'\n');
    }
    pem.extend_from_slice(PEM_END.as_bytes());
    pem.push(b'\n');
    pem
}

/// Text of the refusal of a damaged encrypted wallet key file.
pub const DAMAGED: &str = "This wallet key file is damaged. Restore it from your copy.";
/// Text of the refusal of an encrypted wallet key file of a later format.
pub const NEWER: &str = "This wallet key needs a newer basalt.";
/// Text of the refusal of a wrong password.
pub const WRONG_PASSWORD: &str = "Wrong password.";

const SEALED_LABEL: &str = "BASALT ENCRYPTED WALLET";
const SEALED_BEGIN: &str = "-----BEGIN BASALT ENCRYPTED WALLET-----";
const SEALED_END: &str = "-----END BASALT ENCRYPTED WALLET-----";
const SEALED_BYTES: usize = 156;
const SEALED_FILE_BYTES: usize = 512;

/// True when a key file carries the encrypted wallet label.
pub fn is_encrypted(pem: &[u8]) -> bool {
    pem.windows(SEALED_LABEL.len())
        .any(|w| w == SEALED_LABEL.as_bytes())
}

fn hmac(key: &[u8], parts: &[&[u8]]) -> Hmac<Sha256> {
    let mut mac = Hmac::<Sha256>::new_from_slice(key).unwrap();
    for part in parts {
        mac.update(part);
    }
    mac
}

fn checksum(body: &[u8]) -> [u8; 16] {
    Sha256::digest(body)[..16].try_into().unwrap()
}

/// Body of an encrypted wallet key file after the password-free checks.
fn sealed_body(pem: &[u8]) -> Result<[u8; SEALED_BYTES], Error> {
    let damaged = || invalid(DAMAGED);
    if pem.len() > SEALED_FILE_BYTES {
        return Err(damaged());
    }
    let text = std::str::from_utf8(pem).map_err(|_| damaged())?;
    let text = if text.contains('\r') {
        let lf = text.replace("\r\n", "\n");
        if lf.contains('\r') {
            return Err(damaged());
        }
        lf
    } else {
        text.to_string()
    };
    let text = text.strip_suffix('\n').unwrap_or(&text);
    let lines: Vec<&str> = text.split('\n').collect();
    if lines.len() < 3 || lines[0] != SEALED_BEGIN || lines[lines.len() - 1] != SEALED_END {
        return Err(damaged());
    }
    let middle = &lines[1..lines.len() - 1];
    let body = base64::engine::general_purpose::STANDARD_NO_PAD
        .decode(middle.concat())
        .map_err(|_| damaged())?;
    if body.len() < 12 || &body[..8] != b"BASALTKF" {
        return Err(damaged());
    }
    if body[8..12] != [1, 1, 0, 0] {
        return Err(invalid(NEWER));
    }
    if middle.iter().map(|l| l.len()).ne([64, 64, 64, 16]) {
        return Err(damaged());
    }
    let body: [u8; SEALED_BYTES] = body.try_into().map_err(|_| damaged())?;
    if checksum(&body[..140]) != body[140..] {
        return Err(damaged());
    }
    if body[44..76] == [0; 32] {
        return Err(damaged());
    }
    Ok(body)
}

fn scrypt_key(password: &[u8], salt: &[u8]) -> Zeroizing<[u8; 32]> {
    let mut seasoned = b"Basalt/wallet/v1/scrypt\0".to_vec();
    seasoned.extend_from_slice(salt);
    let mut key = Zeroizing::new([0u8; 32]);
    let params = scrypt::Params::new(18, 8, 2, 32).unwrap();
    scrypt::scrypt(password, &seasoned, &params, key.as_mut()).unwrap();
    key
}

fn derived(k: &[u8], label: &[u8], head: &[u8]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(
        hmac(k, &[label, b"\0", head, b"\x01"])
            .finalize()
            .into_bytes()
            .into(),
    )
}

/// Encrypted wallet key file of the 64 key bytes, with this password and salt.
fn seal(key: &[u8; 64], password: &[u8], salt: &[u8; 32]) -> Zeroizing<Vec<u8>> {
    let mut body = [0u8; SEALED_BYTES];
    body[..12].copy_from_slice(b"BASALTKF\x01\x01\0\0");
    body[12..44].copy_from_slice(salt);
    body[44..76].copy_from_slice(&key[32..]);
    let k = scrypt_key(password, salt);
    let pad = derived(&*k, b"Basalt/wallet/v1/pad", &body[..76]);
    let m = derived(&*k, b"Basalt/wallet/v1/mac", &body[..76]);
    for i in 0..32 {
        body[76 + i] = key[i] ^ pad[i];
    }
    let tag = hmac(&*m, &[&body[..108]]).finalize().into_bytes();
    body[108..140].copy_from_slice(&tag);
    let sum = checksum(&body[..140]);
    body[140..].copy_from_slice(&sum);
    let text = base64::engine::general_purpose::STANDARD_NO_PAD.encode(body);
    let mut pem = Zeroizing::new(Vec::with_capacity(320));
    pem.extend_from_slice(SEALED_BEGIN.as_bytes());
    pem.push(b'\n');
    for line in text.as_bytes().chunks(64) {
        pem.extend_from_slice(line);
        pem.push(b'\n');
    }
    pem.extend_from_slice(SEALED_END.as_bytes());
    pem.push(b'\n');
    pem
}

/// Encrypted wallet key file of an unencrypted wallet key PEM, with a fresh salt.
pub fn encrypt_key(pem: &[u8], password: &[u8]) -> Result<Zeroizing<Vec<u8>>, Error> {
    private_key(pem)?;
    Ok(seal(&*private_bytes(pem)?, password, &*random::<32>()?))
}

/// True when two unencrypted wallet key files hold the same 64 key bytes.
pub fn same_key(a: &[u8], b: &[u8]) -> bool {
    matches!((private_bytes(a), private_bytes(b)), (Ok(a), Ok(b)) if *a == *b)
}

/// Unencrypted wallet key PEM of an encrypted wallet key file opened with its password.
pub fn decrypt_key(pem: &[u8], password: &[u8]) -> Result<Zeroizing<Vec<u8>>, Error> {
    let body = sealed_body(pem)?;
    let k = scrypt_key(password, &body[12..44]);
    let m = derived(&*k, b"Basalt/wallet/v1/mac", &body[..76]);
    hmac(&*m, &[&body[..108]])
        .verify_slice(&body[108..140])
        .map_err(|_| invalid(WRONG_PASSWORD))?;
    let pad = derived(&*k, b"Basalt/wallet/v1/pad", &body[..76]);
    let mut key = Zeroizing::new([0u8; 64]);
    for i in 0..32 {
        key[i] = body[76 + i] ^ pad[i];
    }
    key[32..].copy_from_slice(&body[44..76]);
    let plain = private_pem(&key);
    private_key(&plain).map_err(|_| invalid(DAMAGED))?;
    Ok(plain)
}

/// Public key of a wallet key file; an unencrypted one must match its secret half.
pub fn public_key(pem: &[u8]) -> Result<[u8; 32], Error> {
    if is_encrypted(pem) {
        return Ok(sealed_body(pem)?[44..76].try_into().unwrap());
    }
    let key: [u8; 32] = private_bytes(pem)?[32..].try_into().unwrap();
    if key == [0; 32] {
        return Err(invalid("public key must be nonzero"));
    }
    private_key(pem)?;
    Ok(key)
}

/// Bytes of a key file, refusing links, anything but a regular file, and files open to others.
pub fn read_key(path: &Path) -> Result<Zeroizing<Vec<u8>>, Error> {
    let mut file = open_file(path).map_err(os)?;
    let info = file.metadata().map_err(os)?;
    if !info.is_file() {
        return Err(invalid("key must be a regular file"));
    }
    owned_private(path, &info)?;
    let mut data = Zeroizing::new(Vec::new());
    Read::by_ref(&mut file)
        .take(KEY_FILE_BYTES as u64 + 1)
        .read_to_end(&mut data)
        .map_err(os)?;
    if data.len() > KEY_FILE_BYTES {
        return Err(invalid(if is_encrypted(&data) {
            DAMAGED
        } else {
            NOT_A_KEY
        }));
    }
    Ok(data)
}

/// Bytes of a backup copy of a key file, whatever its owner and permissions; refuses links and anything but a regular file.
pub fn read_backup(path: &Path) -> Result<Zeroizing<Vec<u8>>, Error> {
    let mut file = open_file(path).map_err(os)?;
    if !file.metadata().map_err(os)?.is_file() {
        return Err(invalid("key must be a regular file"));
    }
    let mut data = Zeroizing::new(Vec::new());
    Read::by_ref(&mut file)
        .take(KEY_FILE_BYTES as u64 + 1)
        .read_to_end(&mut data)
        .map_err(os)?;
    if data.len() > KEY_FILE_BYTES {
        return Err(invalid(if is_encrypted(&data) {
            DAMAGED
        } else {
            NOT_A_KEY
        }));
    }
    Ok(data)
}

/// Refuse a key file not owned by the caller or readable or writable by others.
#[cfg(unix)]
fn owned_private(path: &Path, info: &fs::Metadata) -> Result<(), Error> {
    // SAFETY: getuid has no preconditions.
    if info.uid() != unsafe { getuid() } {
        return Err(invalid(format!(
            "The key file {} belongs to another user. Use a key file you own.",
            shown_path(path)
        )));
    }
    if info.mode() & 0o077 != 0 {
        return Err(invalid(format!(
            "The key file {0} must be closed to other users. Fix it with: chmod 600 {0}",
            shown_path(path)
        )));
    }
    Ok(())
}

#[cfg(windows)]
fn owned_private(_: &Path, _: &fs::Metadata) -> Result<(), Error> {
    Ok(())
}

fn open_file(path: &Path) -> std::io::Result<File> {
    basalt_base::open_plain(path)
}

#[cfg(unix)]
fn private_file(options: &mut OpenOptions) -> &mut OpenOptions {
    options.mode(0o600)
}

#[cfg(windows)]
fn private_file(options: &mut OpenOptions) -> &mut OpenOptions {
    options
}

/// Write a new private file (mode 0600) at a path that must not exist yet.
pub fn save_key(path: &Path, data: &[u8]) -> Result<(), Error> {
    if path.file_name().is_none() || path.as_os_str().to_string_lossy().ends_with('/') {
        return Err(invalid("expected a key filename"));
    }
    if fs::symlink_metadata(path).is_ok() {
        return Err(invalid(format!(
            "A file already exists at {}. Choose a new path.",
            shown_path(path)
        )));
    }
    let directory = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let temporary = loop {
        let name = directory.join(format!(".tmp{:016x}", u64::from_le_bytes(*random()?)));
        match private_file(OpenOptions::new().write(true).create_new(true)).open(&name) {
            Ok(file) => {
                #[cfg(windows)]
                if !restrict(&name, false) {
                    drop(file);
                    fs::remove_file(&name).ok();
                    return Err(invalid(format!(
                        "Could not restrict {} to your account, so no key was written.",
                        shown_path(path)
                    )));
                }
                break (name, file);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(os(e)),
        }
    };
    let (name, mut file): (_, File) = temporary;
    let result = (|| {
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
        file.write_all(data)?;
        file.sync_all()?;
        fs::hard_link(&name, path)
    })();
    drop(file);
    let removed = fs::remove_file(&name);
    let synced = sync_directory(directory);
    match (result, removed) {
        (Err(e), Ok(())) => Err(os(e)),
        (Err(e), Err(r)) => Err(invalid(format!(
            "{e}. The temporary file {} could not be removed ({r}); delete it.",
            shown_path(&name)
        ))),
        (Ok(()), Err(r)) => Err(invalid(format!(
            "The key was written to {}, but the temporary file {} could not be removed ({r}); delete it.",
            shown_path(path),
            shown_path(&name)
        ))),
        (Ok(()), Ok(())) => synced.map_err(|e| {
            invalid(format!(
                "The key was written to {}, but its folder could not be saved to disk ({e}). Keep this key; do not create another.",
                shown_path(path)
            ))
        }),
    }
}

/// The path of `file` under the Windows folder `root` (the value of `SystemRoot`), which must be absolute.
pub fn system_file(root: Option<std::ffi::OsString>, file: &str) -> Option<std::path::PathBuf> {
    let root = std::path::PathBuf::from(root?);
    root.is_absolute().then(|| root.join(file))
}

/// The SID in the output of `whoami /user /fo csv /nh`: the text between its last pair of double quotes.
pub fn user_sid(output: &[u8]) -> Option<String> {
    let end = output.iter().rposition(|&b| b == b'"')?;
    let start = output[..end].iter().rposition(|&b| b == b'"')? + 1;
    let sid = std::str::from_utf8(&output[start..end]).ok()?;
    let rest = sid.strip_prefix("S-1-")?;
    (!rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit() || b == b'-'))
        .then(|| sid.to_string())
}

/// Gives the current user alone full access to a file or, with `folder`, to a folder and what it will hold.
#[cfg(windows)]
pub fn restrict(path: &Path, folder: bool) -> bool {
    use std::process::{Command, Stdio};
    let root = std::env::var_os("SystemRoot");
    let (Some(whoami), Some(icacls)) = (
        system_file(root.clone(), "System32\\whoami.exe"),
        system_file(root, "System32\\icacls.exe"),
    ) else {
        return false;
    };
    let Some(user) = Command::new(whoami)
        .args(["/user", "/fo", "csv", "/nh"])
        .stderr(Stdio::null())
        .output()
        .ok()
        .filter(|out| out.status.success())
        .and_then(|out| user_sid(&out.stdout))
    else {
        return false;
    };
    let grant = if folder {
        format!("*{user}:(OI)(CI)F")
    } else {
        format!("*{user}:F")
    };
    Command::new(icacls)
        .arg(path)
        .args(["/inheritance:r", "/grant:r", &grant])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success())
}

/// Refuses a folder for keys that is a link, not a folder, or open to changes by other users.
pub fn key_folder(path: &Path) -> Result<(), Error> {
    let info = fs::symlink_metadata(path).map_err(os)?;
    #[cfg(unix)]
    // SAFETY: getuid has no preconditions.
    let owned = info.uid() == unsafe { getuid() } && info.mode() & 0o022 == 0;
    #[cfg(windows)]
    let owned = true;
    if !info.is_dir() || !owned {
        return Err(invalid(format!(
            "{0} must be a folder you own that other users cannot change. Fix it with: chmod go-w {0}",
            shown_path(path)
        )));
    }
    Ok(())
}

#[cfg(unix)]
fn sync_directory(directory: &Path) -> std::io::Result<()> {
    File::open(directory)?.sync_all()
}

#[cfg(windows)]
fn sync_directory(_: &Path) -> std::io::Result<()> {
    Ok(())
}

/// Generate a wallet key, save it as PEM, and return its public key.
pub fn create_key(path: &Path) -> Result<[u8; 32], Error> {
    create_key_with(path, None)
}

/// Generate a wallet key and save it, encrypted with this password when one is given; its public key.
pub fn create_key_with(path: &Path, password: Option<&[u8]>) -> Result<[u8; 32], Error> {
    if fs::symlink_metadata(path).is_ok() {
        return Err(invalid(format!(
            "A file already exists at {}. Choose another path with --key.",
            shown_path(path)
        )));
    }
    let (_, secret) = KG::keygen_from_seed::<16>(&*random()?, &*random()?, &*random()?);
    let pem = private_pem(&Zeroizing::new(secret.into_bytes()));
    let key = public_key(&pem)?;
    let trial = private_key(&pem)?
        .try_sign(&[0; 32], WALLET_CONTEXT.as_bytes(), true)
        .map_err(|_| invalid(format!("Could not sign with the {SCHEME} wallet key.")))?;
    check_signature(&key, &[0; 32], &trial)?;
    match password {
        Some(password) => save_key(path, &encrypt_key(&pem, password)?)?,
        None => save_key(path, &pem)?,
    }
    Ok(key)
}

/// The first words of the refusal when a pending replacement of a key file is left.
pub const INTERRUPTED: &str = "An earlier change of this key file was interrupted. Check the two files, then remove the one you do not need:";

/// The file `.<name><suffix>` beside a key file.
pub fn beside_key(path: &Path, suffix: &str) -> Result<std::path::PathBuf, Error> {
    let name = path
        .file_name()
        .ok_or_else(|| invalid("expected a key filename"))?;
    let mut beside = std::ffi::OsString::from(".");
    beside.push(name);
    beside.push(suffix);
    Ok(path.with_file_name(beside))
}

/// Refuses with the interrupted message when a pending replacement of this key file is left.
pub fn no_pending(path: &Path) -> Result<(), Error> {
    let pending = beside_key(path, ".pending")?;
    if fs::symlink_metadata(&pending).is_ok() {
        return Err(invalid(format!(
            "{INTERRUPTED}\n{}\n{}",
            shown_path(path),
            shown_path(&pending)
        )));
    }
    Ok(())
}

/// Replaces a key file in place through a private `.<name>.pending` file that `check` accepts once written.
pub fn replace_key(
    path: &Path,
    data: &[u8],
    check: impl Fn(&[u8]) -> Result<(), Error>,
) -> Result<(), Error> {
    let pending = beside_key(path, ".pending")?;
    let directory = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let mut file =
        match private_file(OpenOptions::new().write(true).create_new(true)).open(&pending) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                return Err(no_pending(path).err().unwrap_or_else(|| os(e)))
            }
            Err(e) => return Err(os(e)),
        };
    let result = (|| {
        #[cfg(windows)]
        if !restrict(&pending, false) {
            return Err(invalid(format!(
                "Could not restrict {} to your account, so the key was not changed.",
                shown_path(&pending)
            )));
        }
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(os)?;
        file.write_all(data).map_err(os)?;
        file.sync_all().map_err(os)
    })();
    drop(file);
    let result = result
        .and_then(|()| check(&read_key(&pending)?))
        .and_then(|()| fs::rename(&pending, path).map_err(os));
    if result.is_err() {
        fs::remove_file(&pending).ok();
    }
    result?;
    sync_directory(directory).ok();
    Ok(())
}

/// Moves a key file to a new path that must not exist: a hard link, then the old name removed.
pub fn move_key(from: &Path, to: &Path) -> Result<(), Error> {
    let folder = match to.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    fs::hard_link(from, to).map_err(os)?;
    sync_directory(folder).ok();
    unlinked(fs::remove_file(from), from, to)?;
    sync_directory(folder).ok();
    Ok(())
}

/// The first line of the refusal when a moved key file keeps both names.
pub const TWO_NAMES: &str = "The wallet key now has two names. Remove the one you do not need:";

fn unlinked(removed: std::io::Result<()>, from: &Path, to: &Path) -> Result<(), Error> {
    removed.map_err(|_| {
        invalid(format!(
            "{TWO_NAMES}\n{}\n{}",
            shown_path(from),
            shown_path(to)
        ))
    })
}

/// Vault address of a wallet key on a domain and program.
pub fn vault_address(key: &[u8], domain: &[u8], program: &[u8]) -> Result<Pubkey, Error> {
    let program = Pubkey(
        program
            .try_into()
            .map_err(|_| invalid("expected a 32-byte program"))?,
    );
    Pubkey::find_program_address(&[VAULT_SEED, domain, key], &program)
        .map(|(address, _)| address)
        .ok_or_else(|| invalid("These seeds give no vault address."))
}

fn u64_at(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

/// SHA-256 of a complete wallet request after checking it belongs to this key.
pub fn request_digest(key: &[u8; 32], message: &[u8]) -> Result<[u8; 32], Error> {
    let incomplete = || invalid("Only a complete wallet request can be signed.");
    let tag: &[u8] = [
        &b"Basalt/withdraw/3"[..],
        b"Basalt/plan/3",
        b"Basalt/execute/3",
    ]
    .into_iter()
    .find(|tag| message.starts_with(tag))
    .ok_or_else(incomplete)?;
    let scope = &message[tag.len()..message.len().min(tag.len() + 128)];
    let fields = message.get(tag.len() + 160..).unwrap_or_default();
    let part = |i: usize| scope.get(i * 32..i * 32 + 32).unwrap_or_default();
    let (domain, program, vault, request_key) = (part(0), part(1), part(2), part(3));
    if scope.len() != 128
        || domain.iter().all(|b| *b == 0)
        || program.iter().all(|b| *b == 0)
        || request_key != key
        || vault != vault_address(key, domain, program)?.0
    {
        return Err(invalid(
            "The request does not match this wallet key and network.",
        ));
    }
    let sponsor = message.get(tag.len() + 128..tag.len() + 160);
    if sponsor.is_some_and(|sponsor| [&[0; 32][..], vault, program].contains(&sponsor)) {
        return Err(invalid(
            "The sponsor must be the fee address that will send the request.",
        ));
    }
    let (nonce, expiry);
    if tag == b"Basalt/withdraw/3" && fields.len() == 56 {
        let amount = u64_at(fields, 32);
        (nonce, expiry) = (u64_at(fields, 40), u64_at(fields, 48));
        if amount == 0 || [vault, program, &[0; 32]].contains(&&fields[..32]) {
            return Err(invalid("Check the amount and recipient address."));
        }
    } else if tag == b"Basalt/plan/3" && fields.len() == 48 {
        (nonce, expiry) = (u64_at(fields, 0), u64_at(fields, 8));
    } else if tag == b"Basalt/execute/3" && fields.len() >= 49 {
        (nonce, expiry) = (u64_at(fields, 0), u64_at(fields, 8));
        let count = fields[48] as usize;
        if &fields[16..48] == program || count > 61 || fields.len() < 49 + count * 33 {
            return Err(invalid("The asset request is incomplete or invalid."));
        }
        let mut flags: Vec<(&[u8], u8)> = Vec::new();
        for entry in fields[49..49 + 33 * count].chunks(33) {
            let (address, flag) = (&entry[..32], entry[32]);
            let known = flags.iter().find(|(a, _)| *a == address).map(|(_, f)| *f);
            if flag > 3 || known.is_some_and(|f| f != flag) {
                return Err(invalid("The asset request gives conflicting permissions."));
            }
            if known.is_none() {
                flags.push((address, flag));
            }
        }
    } else {
        return Err(incomplete());
    }
    if expiry == 0 || nonce == u64::MAX {
        return Err(invalid("Choose a valid request number and expiry."));
    }
    Ok(Sha256::digest(message).into())
}

/// Digest and SLH-DSA signature of a wallet request, checked with the onchain verifier.
pub fn sign_request(
    pem: &[u8],
    key: &[u8; 32],
    message: &[u8],
) -> Result<([u8; 32], Vec<u8>), Error> {
    let digest = request_digest(key, message)?;
    let secret = private_key(pem)?;
    let signature = secret
        .try_sign(&digest, WALLET_CONTEXT.as_bytes(), true)
        .map_err(|_| invalid(format!("Could not sign with the {SCHEME} wallet key.")))?;
    check_signature(key, &digest, &signature)?;
    Ok((digest, signature.to_vec()))
}

/// Verify a wallet signature over a digest with the onchain verifier code.
pub fn check_signature(key: &[u8; 32], digest: &[u8; 32], signature: &[u8]) -> Result<(), Error> {
    let signature: &[u8; SIGNATURE_BYTES] = signature
        .try_into()
        .map_err(|_| invalid(format!("expected a {SIGNATURE_BYTES}-byte signature")))?;
    if !basalt_slh::verify(key, WALLET_CONTEXT.as_bytes(), digest, signature) {
        return Err(invalid(
            "The signature does not verify with this wallet key.",
        ));
    }
    Ok(())
}

/// Refuse a key directory that is not a private directory owned by the caller.
pub fn private_directory(path: &Path, create: bool) -> Result<(), Error> {
    if create {
        #[cfg(unix)]
        let created = fs::DirBuilder::new().mode(0o700).create(path);
        #[cfg(windows)]
        let created = fs::create_dir(path);
        match created {
            Ok(()) => {
                #[cfg(windows)]
                if !restrict(path, true) {
                    fs::remove_dir(path).ok();
                    return Err(invalid(format!(
                        "Could not restrict the folder {} to your account, so it was not kept.",
                        shown_path(path)
                    )));
                }
                sync_directory(match path.parent() {
                    Some(parent) if !parent.as_os_str().is_empty() => parent,
                    _ => Path::new("."),
                })
                .map_err(os)?
            }
            Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => return Err(os(e)),
            Err(_) => {}
        }
    }
    let info = match fs::symlink_metadata(path) {
        Ok(info) => info,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && !create => return Ok(()),
        Err(e) => return Err(os(e)),
    };
    #[cfg(unix)]
    // SAFETY: getuid has no preconditions.
    let private = info.uid() == unsafe { getuid() } && info.mode() & 0o7777 == 0o700;
    #[cfg(windows)]
    let private = !info.file_type().is_symlink();
    if !info.is_dir() || !private {
        return Err(invalid(format!(
            "{} must be a private directory you own with mode 0700.",
            shown_path(path)
        )));
    }
    Ok(())
}

#[cfg(unix)]
extern "C" {
    fn getuid() -> u32;
}

/// Fee key from a Solana JSON keypair file.
pub fn read_fee_key(path: &Path) -> Result<SigningKey, Error> {
    let refused = || {
        invalid(format!(
            "Could not open the fee key at {}. Check --fees or run basalt new.",
            shown_path(path)
        ))
    };
    let mut file = open_file(path).map_err(|_| refused())?;
    let info = file.metadata().map_err(|_| refused())?;
    if !info.is_file() {
        return Err(refused());
    }
    owned_private(path, &info)?;
    let mut data = Zeroizing::new(String::new());
    Read::by_ref(&mut file)
        .take(4097)
        .read_to_string(&mut data)
        .map_err(|_| refused())?;
    if data.chars().count() > 4096 {
        return Err(refused());
    }
    fee_key_from_json(&data).ok_or_else(refused)
}

/// Fee key from the text of a Solana JSON keypair file.
pub fn fee_key_from_json(text: &str) -> Option<SigningKey> {
    let bytes = Zeroizing::new(serde_json::from_str::<Vec<u8>>(text).ok()?);
    let bytes: Zeroizing<[u8; 64]> = Zeroizing::new(bytes.as_slice().try_into().ok()?);
    SigningKey::from_keypair_bytes(&bytes).ok()
}

/// New random fee key.
pub fn create_fee_key() -> Result<SigningKey, Error> {
    Ok(SigningKey::from_bytes(&*random()?))
}

/// Fee key file text, as Solana tools write it.
pub fn fee_key_json(key: &SigningKey) -> Zeroizing<String> {
    let bytes = Zeroizing::new(key.to_keypair_bytes());
    Zeroizing::new(serde_json::to_string(&bytes[..]).unwrap())
}

/// Ed25519 signature by the fee key.
pub fn fee_signature(key: &SigningKey, message: &[u8]) -> [u8; 64] {
    key.sign(message).to_bytes()
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_failed_removal_keeps_both_names() {
        let (from, to) = (Path::new("a.pem"), Path::new("b.pem"));
        assert!(unlinked(Ok(()), from, to).is_ok());
        let fail = unlinked(Err(std::io::Error::other("x")), from, to).unwrap_err();
        assert_eq!(
            fail.to_string(),
            format!("{TWO_NAMES}\n{}\n{}", shown_path(from), shown_path(to))
        );
    }

    use super::*;

    const V1: &str = "QkFTQUxUS0YBAQAAAAECAwQFBgcICQoLDA0ODxAREhMUFRYXGBkaGxwdHh9Q21fo\n8D8Ct8Zw5GEfB8jPPJHpPNPoWGMSM3Rl1ksgVr3xDfTkj2Nxz6QaDSFMaK29UCtE\nqdY/mZeHdYHk98arO6c0Z9FF5SGRElFMwCgHpVFjgTzi2G/tNPi5TerxOc5CTebr\n90GiEyv/o69n7Gl0\n";
    const V2: &str = "QkFTQUxUS0YBAQAAICEiIyQlJicoKSorLC0uLzAxMjM0NTY3ODk6Ozw9Pj9Q21fo\n8D8Ct8Zw5GEfB8jPPJHpPNPoWGMSM3Rl1ksgVqsYUNsl0U/F6XEfW2cO8mb7b+LW\nqnZ0mK3oZ42ELpIaxxiE2bVH1/s5KU2RKKRVhQYubEaqnF3KJZ5oppARh9XwrRmK\nOgQ6HEblXaCuFaok\n";
    const P2: &[u8] = b" Caf\xc3\xa9 wallet vector! ";

    fn file(body: &str) -> Vec<u8> {
        format!("{SEALED_BEGIN}\n{body}{SEALED_END}\n").into_bytes()
    }

    fn key() -> [u8; 64] {
        hex::decode("1010a04fbdbbe331ef54e52b4e58bcb00a7334ac5998af386cd155d989d6246c50db57e8f03f02b7c670e4611f07c8cf3c91e93cd3e8586312337465d64b2056").unwrap().try_into().unwrap()
    }

    fn salt(first: u8) -> [u8; 32] {
        core::array::from_fn(|i| first + i as u8)
    }

    fn rebuilt(mut body: [u8; SEALED_BYTES]) -> Vec<u8> {
        let sum = checksum(&body[..140]);
        body[140..].copy_from_slice(&sum);
        encoded(body)
    }

    fn encoded(body: [u8; SEALED_BYTES]) -> Vec<u8> {
        let text = base64::engine::general_purpose::STANDARD_NO_PAD.encode(body);
        let lines: Vec<&str> = text
            .as_bytes()
            .chunks(64)
            .map(|c| std::str::from_utf8(c).unwrap())
            .collect();
        file(&(lines.join("\n") + "\n"))
    }

    fn text(result: Result<impl Sized, Error>) -> String {
        match result {
            Err(Error::Invalid(text)) => text,
            _ => panic!("expected a refusal"),
        }
    }

    #[test]
    fn vectors_rejections_and_fresh_salts() {
        let plain = private_pem(&key());
        let one = seal(&key(), b"Basalt vector only!", &salt(0));
        assert_eq!(*one, file(V1));
        let two = seal(&key(), P2, &salt(0x20));
        assert_eq!(*two, file(V2));
        assert_eq!(*decrypt_key(&one, b"Basalt vector only!").unwrap(), *plain);
        assert_eq!(*decrypt_key(&two, P2).unwrap(), *plain);
        assert!(is_encrypted(&two) && !is_encrypted(&plain));
        assert_eq!(public_key(&two).unwrap(), key()[32..]);
        assert!(private_key(&two).is_err());
        let body = sealed_body(&two).unwrap();
        let mut raw = body;
        raw[76] ^= 1;
        assert_eq!(text(public_key(&encoded(raw))), DAMAGED);
        assert_eq!(text(decrypt_key(&encoded(raw), P2)), DAMAGED);
        assert_eq!(text(decrypt_key(&rebuilt(raw), P2)), WRONG_PASSWORD);
        assert_eq!(
            text(decrypt_key(&two, b" Cafe\xcc\x81 wallet vector! ")),
            WRONG_PASSWORD
        );
        let mut newer = body;
        newer[9] = 2;
        assert_eq!(text(decrypt_key(&rebuilt(newer), P2)), NEWER);
        assert_eq!(text(public_key(&encoded(newer))), NEWER);
        let mut later = b"BASALTKF\x02\x01\0\0".to_vec();
        later.resize(100, 7);
        let later = base64::engine::general_purpose::STANDARD_NO_PAD.encode(later);
        let later = file(&format!("{}\n{}\n", &later[..64], &later[64..]));
        assert_eq!(text(decrypt_key(&later, P2)), NEWER);
        let mut wrong_root = key();
        wrong_root[63] ^= 1;
        let sealed = seal(&wrong_root, P2, &salt(0x20));
        assert_eq!(public_key(&sealed).unwrap(), wrong_root[32..]);
        assert_eq!(text(decrypt_key(&sealed, P2)), DAMAGED);
        let crlf = String::from_utf8(two.to_vec())
            .unwrap()
            .replace('\n', "\r\n");
        assert_eq!(public_key(crlf.as_bytes()).unwrap(), key()[32..]);
        assert_eq!(public_key(&two[..two.len() - 1]).unwrap(), key()[32..]);
        let mut long = two.to_vec();
        long.resize(513, b'\n');
        let mut spaced = two.to_vec();
        spaced[50] = b' ';
        let padded = file(&V2.replace("Faok\n", "Fao=\n"));
        for bad in [
            [&two[..], &two[..]].concat(),
            [&two[..], b"x"].concat(),
            spaced,
            padded,
            long,
        ] {
            assert_eq!(text(public_key(&bad)), DAMAGED);
        }
        assert_eq!(text(decrypt_key(&two, b"wrong")), WRONG_PASSWORD);
        let one = encrypt_key(&plain, b"pw").unwrap();
        let two = encrypt_key(&plain, b"pw").unwrap();
        assert_ne!(*one, *two);
        assert_eq!(*decrypt_key(&one, b"pw").unwrap(), *plain);
    }

    #[test]
    fn format_refusals_need_no_password() {
        let two = file(V2);
        let body = sealed_body(&two).unwrap();
        let mut zero = body;
        zero[44..76].fill(0);
        let mut magic = body;
        magic[0] ^= 1;
        let b64 = base64::engine::general_purpose::STANDARD_NO_PAD.encode(body);
        let wrapped = file(&format!(
            "{}\n{}\n{}\n{}\n",
            &b64[..60],
            &b64[60..124],
            &b64[124..188],
            &b64[188..]
        ));
        let bare_cr = String::from_utf8(two.clone())
            .unwrap()
            .replacen('\n', "\r", 2);
        for bad in [rebuilt(zero), rebuilt(magic), wrapped, bare_cr.into_bytes()] {
            assert_eq!(text(public_key(&bad)), DAMAGED);
        }
    }

    #[test]
    fn the_sid_is_read_from_raw_whoami_output() {
        let out = b"\"PC\\Ren\xe9, J\x82 R\",\"S-1-5-21-1004336348-1177238915-682003330-1001\"\r\n";
        assert_eq!(
            super::user_sid(out).as_deref(),
            Some("S-1-5-21-1004336348-1177238915-682003330-1001")
        );
        for bad in [
            &b"\"PC\\a\",\"S-1-\"\r\n"[..],
            b"\"PC\\a\",\"S-1-5 x\"",
            b"PC\\a",
            b"\"S-2-5\"",
        ] {
            assert_eq!(super::user_sid(bad), None);
        }
    }
}
