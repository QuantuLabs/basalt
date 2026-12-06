//! The pending send file beside the keys: the wallet, network, request number, last slot and last block height of a send in flight.

use basalt_base::{Error, Pubkey};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const FIELDS: [&str; 5] = [
    "wallet",
    "network",
    "request",
    "last_slot",
    "last_block_height",
];
/// Numbers above this are not read from a pending send file.
pub const NUMBER_LIMIT: u64 = 1 << 63;
/// The refusal of an endpoint answer that cannot be right.
pub const UNSOUND: &str =
    "The endpoint answered a slot that cannot be right. Try again or choose another endpoint.";

static PLACE: Mutex<Option<(PathBuf, String)>> = Mutex::new(None);

/// Keeps pending send files in `folder` for the network `network`.
pub fn pending_in(folder: &Path, network: &str) {
    *PLACE.lock().unwrap_or_else(|e| e.into_inner()) =
        Some((folder.to_path_buf(), network.to_string()));
}

/// Keeps no pending send file.
pub fn pending_off() {
    *PLACE.lock().unwrap_or_else(|e| e.into_inner()) = None;
}

/// The pending send file of a wallet and the network name, when a folder is set.
pub fn place(wallet: &Pubkey) -> Option<(PathBuf, String)> {
    PLACE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .map(|(folder, network)| (folder.join(format!("pending-{wallet}")), network.clone()))
}

/// A send in flight: wallet, network, request number, last slot and the last block height of its latest blockhash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pending {
    pub wallet: String,
    pub network: String,
    pub request: u64,
    pub last_slot: u64,
    pub last_block_height: u64,
}

/// The refusal of a file at the pending send place that is not a pending send file.
pub fn not_pending(path: &Path) -> Error {
    Error::Invalid(format!(
        "{} is not a pending send file, so it is left as it is. If no send of this wallet is in flight, remove it and run the command again.",
        path.display()
    ))
}

/// The pending send file at `path`; none when there is none; refused when it is not one or not closed to others.
pub fn read(path: &Path) -> Result<Option<Pending>, Error> {
    let not_kind = || not_pending(path);
    let mut file = match basalt_base::open_plain(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Ok(file) => file,
        Err(_) => return Err(not_kind()),
    };
    let meta = file.metadata().map_err(|_| not_kind())?;
    if !meta.is_file() || meta.len() > 4096 {
        return Err(not_kind());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        extern "C" {
            fn getuid() -> u32;
        }
        // SAFETY: getuid has no preconditions.
        if meta.uid() != unsafe { getuid() } {
            return Err(Error::Invalid(format!(
                "The pending send file {} belongs to another user. Remove it.",
                path.display()
            )));
        }
        if meta.mode() & 0o022 != 0 {
            return Err(Error::Invalid(format!(
                "The pending send file {0} must be yours and closed to changes by other users. Fix it with: chmod 600 {0}",
                path.display()
            )));
        }
    }
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut std::io::Read::take(&mut file, 4097), &mut bytes)
        .map_err(|_| not_kind())?;
    let text = String::from_utf8_lossy(&bytes);
    let mut fields = std::collections::BTreeMap::new();
    for line in text.lines() {
        let Some((name, value)) = line.split_once('=') else {
            return Err(not_kind());
        };
        if !FIELDS.contains(&name) || fields.insert(name, value).is_some() {
            return Err(not_kind());
        }
    }
    let number = |name: &str| {
        fields
            .get(name)
            .filter(|value| !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()))
            .and_then(|value| value.parse::<u64>().ok())
            .filter(|value| *value <= NUMBER_LIMIT)
            .ok_or_else(not_kind)
    };
    if fields.len() != FIELDS.len() {
        return Err(not_kind());
    }
    Ok(Some(Pending {
        wallet: fields["wallet"].to_string(),
        network: fields["network"].to_string(),
        request: number("request")?,
        last_slot: number("last_slot")?,
        last_block_height: number("last_block_height")?,
    }))
}

/// Writes the pending send file atomically, readable by the owner only; refuses to replace a file of another kind.
pub fn write(path: &Path, pending: &Pending) -> Result<(), Error> {
    use std::io::Write;
    read(path)?;
    if [
        pending.request,
        pending.last_slot,
        pending.last_block_height,
    ]
    .iter()
    .any(|number| *number > NUMBER_LIMIT)
    {
        return Err(Error::Invalid(UNSOUND.to_string()));
    }
    let text = format!(
        "wallet={}\nnetwork={}\nrequest={}\nlast_slot={}\nlast_block_height={}\n",
        pending.wallet,
        pending.network,
        pending.request,
        pending.last_slot,
        pending.last_block_height
    );
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let temporary = path.with_file_name(format!(
        ".pending-{}.{}.{stamp}",
        pending.wallet,
        std::process::id()
    ));
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let written = options.open(&temporary).and_then(|mut file| {
        file.write_all(text.as_bytes())
            .and_then(|()| file.sync_all())
            .and_then(|()| std::fs::rename(&temporary, path))
    });
    #[cfg(unix)]
    let written = written.and_then(|()| {
        let folder = path
            .parent()
            .filter(|folder| !folder.as_os_str().is_empty());
        std::fs::File::open(folder.unwrap_or(Path::new("."))).and_then(|dir| dir.sync_all())
    });
    if let Err(error) = written {
        let _ = std::fs::remove_file(&temporary);
        return Err(Error::Invalid(format!(
            "Could not write {}: {error}",
            path.display()
        )));
    }
    Ok(())
}

/// Refuses before anything is signed when the folder of `path` cannot hold a pending send file.
pub fn writable(path: &Path) -> Result<(), Error> {
    let folder = path.parent().unwrap_or(Path::new("."));
    let probe = folder.join(format!(".pending-probe.{}", std::process::id()));
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    match options.open(&probe) {
        Ok(_) => {
            let _ = std::fs::remove_file(&probe);
            Ok(())
        }
        Err(_) => Err(Error::Invalid(format!(
            "Could not write in the key folder {}: a send keeps its pending file there. Make the folder writable and run the command again.",
            folder.display()
        ))),
    }
}

/// Removes the pending send file when it holds request `request` and, if given, last slot `last_slot`.
pub fn drop(path: &Path, request: u64, last_slot: Option<u64>) -> Result<(), Error> {
    if read(path)?.is_some_and(|found| {
        found.request == request && last_slot.is_none_or(|slot| slot == found.last_slot)
    }) {
        std::fs::remove_file(path).map_err(|error| {
            Error::Invalid(format!("Could not remove {}: {error}", path.display()))
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("basalt-pending-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn numbers_above_the_limit_leave_no_file() {
        let dir = folder("limit");
        let path = dir.join("pending-W");
        for (last_slot, last_block_height) in [(NUMBER_LIMIT + 1, 2000), (1150, u64::MAX)] {
            let pending = Pending {
                wallet: "W".into(),
                network: "local".into(),
                request: 7,
                last_slot,
                last_block_height,
            };
            assert_eq!(write(&path, &pending), Err(Error::Invalid(UNSOUND.into())));
            assert!(!path.exists());
        }
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);
    }

    #[test]
    fn written_then_read_then_dropped() {
        let dir = folder("cycle");
        let path = dir.join("pending-W");
        let pending = Pending {
            wallet: "W".into(),
            network: "local".into(),
            request: 7,
            last_slot: 1150,
            last_block_height: 2000,
        };
        assert_eq!(read(&path).unwrap(), None);
        write(&path, &pending).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            assert_eq!(std::fs::metadata(&path).unwrap().mode() & 0o777, 0o600);
        }
        assert_eq!(read(&path).unwrap(), Some(pending));
        drop(&path, 7, Some(1151)).unwrap();
        drop(&path, 8, None).unwrap();
        assert!(path.exists());
        drop(&path, 7, Some(1150)).unwrap();
        assert!(!path.exists());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn another_kind_of_file_is_left_as_it_is() {
        let dir = folder("kind");
        let path = dir.join("pending-W");
        std::fs::write(&path, b"secret key\n").unwrap();
        let pending = Pending {
            wallet: "W".into(),
            network: "local".into(),
            request: 1,
            last_slot: 2,
            last_block_height: 3,
        };
        assert!(write(&path, &pending).is_err());
        assert!(drop(&path, 1, None).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), b"secret key\n");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_link_is_not_followed() {
        let dir = folder("link");
        let target = dir.join("target");
        std::fs::write(
            &target,
            b"wallet=W\nnetwork=local\nrequest=1\nlast_slot=2\nlast_block_height=3\n",
        )
        .unwrap();
        let path = dir.join("pending-W");
        std::os::unix::fs::symlink(&target, &path).unwrap();
        assert!(read(&path).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn every_refused_shape_names_the_way_out() {
        let dir = folder("shapes");
        let path = dir.join("pending-W");
        let line = "wallet=W\nnetwork=local\nrequest=1\nlast_slot=2\n";
        for text in [
            String::new(),
            line.to_string(),
            format!("{line}last_block_height=9223372036854775809\n"),
            format!("{line}last_block_height=\u{661}\n"),
            format!("{line}last_block_height=3\nextra=1\n"),
            "x".repeat(5000),
        ] {
            std::fs::write(&path, &text).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)).unwrap();
            }
            let refused = read(&path).unwrap_err().to_string();
            assert!(
                refused.ends_with(
                    "If no send of this wallet is in flight, remove it and run the command again."
                ),
                "{refused}"
            );
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_folder_that_cannot_be_written_is_refused_first() {
        use std::os::unix::fs::PermissionsExt;
        let dir = folder("closed");
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o500)).unwrap();
        let refused = writable(&dir.join("pending-W"));
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(refused
            .unwrap_err()
            .to_string()
            .starts_with("Could not write in the key folder"));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
