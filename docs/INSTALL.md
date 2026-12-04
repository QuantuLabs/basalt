# Install Basalt

`basalt` is a single executable. It needs nothing else on your machine: no Python, no OpenSSL.

## Install in one line

macOS and Linux:

```sh
curl -fsSL https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.sh | sh
```

Windows (PowerShell):

```powershell
irm https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.ps1 | iex
```

The script downloads the binary for your platform from the latest GitHub release, checks its SHA-256 against the release's `SHA256SUMS`, and refuses to install on a mismatch. It installs to `~/.local/bin/basalt` (Windows: `%LOCALAPPDATA%\Programs\basalt\basalt.exe`) and tells you if that directory is not on your `PATH`. It never uses `sudo`.

Set `BASALT_VERSION=0.1.0` to install a given release, or `BASALT_INSTALL_DIR` to install somewhere else.

Prebuilt binaries: macOS arm64 and x86-64, Linux x86-64 and arm64 (static, musl), Windows x86-64.

## Check the download yourself

Each release has one file per platform, named `basalt-<version>-<target>` (`.exe` on Windows), and a `SHA256SUMS` file. Download your file and `SHA256SUMS` from the release page, then:

```sh
sha256sum --check --ignore-missing SHA256SUMS      # Linux
shasum -a 256 --check --ignore-missing SHA256SUMS  # macOS
```

```powershell
Get-FileHash .\basalt-<version>-x86_64-pc-windows-msvc.exe -Algorithm SHA256
```

On Windows, compare the printed hash with the matching line of `SHA256SUMS`. The release binaries are built by the public workflow `.github/workflows/release.yml` from the tagged commit.

## Build it yourself

Install Rust with [rustup](https://rustup.rs), then build (the file `cli/rust-toolchain.toml` pins Rust 1.98.0; rustup fetches it on the first build):

```sh
git clone https://github.com/QuantuLabs/basalt.git
cd basalt/cli
cargo build --release --locked -p basalt
```

The binary lands in `cli/target/release/basalt` (`basalt.exe` on Windows). Copy it anywhere on your `PATH`.

## Cutting a release (maintainers)

Versions go 0.1.0, 0.1.1 … 0.1.9, then 0.2.0.

1. Set `version` in `cli/app/Cargo.toml` and run `cargo update -p basalt` in `cli/` so `cli/Cargo.lock` carries the new version.
2. Commit: `git commit -am "Release 0.1.1"` and push to `main`.
3. Tag and push the tag: `git tag v0.1.1 && git push origin v0.1.1`.

The release workflow runs only on such a tag. It fails if the tag differs from the `Cargo.toml` version or if any platform fails to build. Otherwise it creates a draft release with the five binaries, `SHA256SUMS` and generated notes; publish the draft by hand on GitHub.
