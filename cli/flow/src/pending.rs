//! The pending send file beside the keys: the wallet, network, request number and last slot of a send in flight.

use basalt_base::{Error, Pubkey};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const FIELDS: [&str; 4] = ["wallet", "network", "request", "last_slot"];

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

/// A send in flight: wallet, network, request number and last slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pending {
    pub wallet: String,
    pub network: String,
    pub request: u64,
    pub last_slot: u64,
}

/// The pending send file at `path`; none when there is none; refused when it is not one or not closed to others.
pub fn read(path: &Path) -> Result<Option<Pending>, Error> {
    let not_kind = || {
        Error::Invalid(format!(
            "{} is not a pending send file, so it is left as it is.",
            path.display()
        ))
    };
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
        if meta.uid() != unsafe { getuid() } || meta.mode() & 0o022 != 0 {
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
    }))
}

/// Writes the pending send file atomically, readable by the owner only; refuses to replace a file of another kind.
pub fn write(path: &Path, pending: &Pending) -> Result<(), Error> {
    use std::io::Write;
    read(path)?;
    let text = format!(
        "wallet={}\nnetwork={}\nrequest={}\nlast_slot={}\n",
        pending.wallet, pending.network, pending.request, pending.last_slot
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
    if let Err(error) = written {
        let _ = std::fs::remove_file(&temporary);
        return Err(Error::Invalid(format!(
            "Could not write {}: {error}",
            path.display()
        )));
    }
    Ok(())
}

/// Removes the pending send file when it is one.
pub fn drop(path: &Path) -> Result<(), Error> {
    if read(path)?.is_some() {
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
    fn written_then_read_then_dropped() {
        let dir = folder("cycle");
        let path = dir.join("pending-W");
        let pending = Pending {
            wallet: "W".into(),
            network: "local".into(),
            request: 7,
            last_slot: 1150,
        };
        assert_eq!(read(&path).unwrap(), None);
        write(&path, &pending).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            assert_eq!(std::fs::metadata(&path).unwrap().mode() & 0o777, 0o600);
        }
        assert_eq!(read(&path).unwrap(), Some(pending));
        drop(&path).unwrap();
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
        };
        assert!(write(&path, &pending).is_err());
        assert!(drop(&path).is_err());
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
            b"wallet=W\nnetwork=local\nrequest=1\nlast_slot=2\n",
        )
        .unwrap();
        let path = dir.join("pending-W");
        std::os::unix::fs::symlink(&target, &path).unwrap();
        assert!(read(&path).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
