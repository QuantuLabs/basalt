//! Plain types shared by the client crates.

use core::fmt;
use core::str::FromStr;
use sha2::{Digest, Sha256};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Pubkey(pub [u8; 32]);

impl Pubkey {
    /// Address derived from seeds and a program, without a bump search.
    pub fn create_program_address(seeds: &[&[u8]], program: &Pubkey) -> Option<Pubkey> {
        if seeds.len() > 16 {
            return None;
        }
        let mut hasher = Sha256::new();
        for seed in seeds {
            if seed.len() > 32 {
                return None;
            }
            hasher.update(seed);
        }
        hasher.update(program.0);
        hasher.update(b"ProgramDerivedAddress");
        let bytes: [u8; 32] = hasher.finalize().into();
        let on_curve = curve25519_dalek::edwards::CompressedEdwardsY(bytes)
            .decompress()
            .is_some();
        (!on_curve).then_some(Pubkey(bytes))
    }

    /// Canonical program-derived address and its bump, or `None` when no bump gives one.
    pub fn find_program_address(seeds: &[&[u8]], program: &Pubkey) -> Option<(Pubkey, u8)> {
        for bump in (0..=255u8).rev() {
            let last = [bump];
            let mut with_bump: Vec<&[u8]> = seeds.to_vec();
            with_bump.push(&last);
            if let Some(address) = Self::create_program_address(&with_bump, program) {
                return Some((address, bump));
            }
        }
        None
    }
}

impl fmt::Display for Pubkey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&bs58::encode(self.0).into_string())
    }
}

impl fmt::Debug for Pubkey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Pubkey {
    type Err = Error;
    fn from_str(text: &str) -> Result<Self, Error> {
        let mut bytes = [0u8; 32];
        match bs58::decode(text).onto(&mut bytes) {
            Ok(32) => Ok(Pubkey(bytes)),
            _ => Err(Error::Invalid(format!("not an address: {text}"))),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccountMeta {
    pub pubkey: Pubkey,
    pub is_signer: bool,
    pub is_writable: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instruction {
    pub program_id: Pubkey,
    pub accounts: Vec<AccountMeta>,
    pub data: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    pub owner: Pubkey,
    pub data: Vec<u8>,
    pub lamports: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The request is refused before anything is sent; the text is shown to the user.
    Refused(String),
    /// The RPC answered with an error or could not be reached.
    Rpc(String),
    /// An input or a stored value is malformed.
    Invalid(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Refused(text) | Error::Rpc(text) | Error::Invalid(text) => f.write_str(text),
        }
    }
}

impl std::error::Error for Error {}

/// Read access to a cluster. The network crate implements it; tests use a recorded stub.
pub trait Reader {
    fn account(&self, address: &Pubkey) -> Result<Option<Account>, Error>;
    fn rpc(&self, method: &str, params: serde_json::Value) -> Result<serde_json::Value, Error>;
    /// A read that always goes to the endpoint, never served from recent answers.
    fn fresh(&self, method: &str, params: serde_json::Value) -> Result<serde_json::Value, Error> {
        self.rpc(method, params)
    }
}

/// A path for a message: full length, with control and direction characters shown as `?`.
pub fn shown_path(path: &std::path::Path) -> String {
    path.display()
        .to_string()
        .chars()
        .map(|c| {
            let direction = matches!(c, '\u{200e}' | '\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}');
            if c.is_control() || direction {
                '?'
            } else {
                c
            }
        })
        .collect()
}

/// Opens a file for reading without following a final link and without waiting on a pipe.
#[cfg(unix)]
pub fn open_plain(path: &std::path::Path) -> std::io::Result<std::fs::File> {
    use std::os::unix::fs::OpenOptionsExt;
    std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
}

/// Opens a file for reading, refusing a link or anything but a regular file at the path.
#[cfg(windows)]
pub fn open_plain(path: &std::path::Path) -> std::io::Result<std::fs::File> {
    if !std::fs::symlink_metadata(path)?.file_type().is_file() {
        return Err(std::io::Error::other("expected a regular file"));
    }
    std::fs::File::open(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn a_final_link_is_not_opened() {
        let dir = std::env::temp_dir().join(format!("basalt-open-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("file");
        let link = dir.join("link");
        std::fs::write(&file, b"x").unwrap();
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(&file, &link).unwrap();
        assert!(open_plain(&file).is_ok());
        assert!(open_plain(&link).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn derives_the_associated_token_address() {
        let owner: Pubkey = "7qZTvJesTLP4tFZ7p83HBEUdQpAUQVLDKrgFtr63CDSx"
            .parse()
            .unwrap();
        let token: Pubkey = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
            .parse()
            .unwrap();
        let mint: Pubkey = "EXuj98vrXnDfxCQJvtQ1rSDeqXLvdi37FsnvCsXBQnJX"
            .parse()
            .unwrap();
        let ata_program: Pubkey = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"
            .parse()
            .unwrap();
        let (address, _) =
            Pubkey::find_program_address(&[&owner.0, &token.0, &mint.0], &ata_program).unwrap();
        assert_eq!(
            Pubkey::find_program_address(&[&[0u8][..]; 16], &ata_program),
            None
        );
        assert_eq!(
            address.to_string(),
            "AY42sK5x8kiZgendEFRxQ795wVBz9pUbY3CGwu2pQdKE"
        );
    }
}
