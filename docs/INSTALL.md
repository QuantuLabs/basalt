# Install Basalt

`basalt` is a single self-contained executable.

## Start with a double click

**Windows:** download `basalt-<version>-windows-x64.zip` from the release page, open it, and double-click `basalt.exe`. The first time, Windows shows "Windows protected your PC": choose More info, then Run anyway.

**macOS:** download the zip for your Mac (`aarch64-apple-darwin` for Apple silicon, `x86_64-apple-darwin` for Intel), double-click it, then double-click `basalt`. The first time, macOS refuses a download it does not know: open System Settings → Privacy & Security and choose Open Anyway (on older versions: right-click the file, then Open).

**Linux:** use the one-line install below, then type `basalt`.

The wallet opens on its screen; every action is in the numbered menu.

## Install in one line

macOS and Linux:

```sh
curl -fsSL https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.sh | sh
```

Windows, in the PowerShell that ships with Windows 10 and 11:

```powershell
irm https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.ps1 | iex
```

The Windows executable is statically linked: it runs on a stock Windows 10 or 11 (x64). On Windows, basalt restricts the key files and the folder it creates to your account; a file you place yourself keeps the rights of its folder. `basalt encrypt` puts a password on the wallet key file; it is asked at every send and cannot be recovered.

To install a given release with that release's own installer:

```sh
curl -fsSL https://raw.githubusercontent.com/QuantuLabs/basalt/v1.0.2/scripts/install.sh | BASALT_VERSION=1.0.2 sh
```

```powershell
$env:BASALT_VERSION = '1.0.2'; irm https://raw.githubusercontent.com/QuantuLabs/basalt/v1.0.2/scripts/install.ps1 | iex
```

The script downloads the binary for your platform from the latest GitHub release, checks its SHA-256 against the release's `SHA256SUMS`, and refuses to install on a mismatch. When the GitHub CLI `gh` is installed, both scripts also verify the release's build attestation and refuse to install if it does not verify; a download override skips that check. Both scripts print the checks they ran. It downloads into the install directory and moves the file into place only after the check, so a failed install keeps the previous `basalt`. It installs to `~/.local/bin/basalt` (Windows: `%LOCALAPPDATA%\Programs\basalt\basalt.exe`), and prints the full path it installed. On Windows it adds that folder to your user `Path`, so `basalt` works in this window and in new ones. On macOS and Linux it tells you if the directory is not on your `PATH`. On every system it tells you if another `basalt` comes first. It never uses `sudo` or administrator rights.

`BASALT_DOWNLOAD_URL` sets another download location; it must start with `https://`.

Set `BASALT_VERSION=1.0.2` to install a given release, or `BASALT_INSTALL_DIR` to install somewhere else.

Prebuilt binaries: macOS arm64 and x86-64, Linux x86-64 and arm64 (static, musl), Windows x86-64.

## Check the download yourself

Each release has one file per platform, named `basalt-<version>-<target>` (`.exe` on Windows), and a `SHA256SUMS` file. The macOS and Windows binaries are also published as zips (`basalt-<version>-<target>.zip`, `basalt-<version>-windows-x64.zip`) holding the same binary named `basalt` or `basalt.exe`; each zip has its own line in `SHA256SUMS` and is checked the same way. Download your file and `SHA256SUMS` from the release page, then:

```sh
sha256sum --check --ignore-missing SHA256SUMS      # Linux
shasum -a 256 --check --ignore-missing SHA256SUMS  # macOS
```

```powershell
Get-FileHash .\basalt-<version>-x86_64-pc-windows-msvc.exe -Algorithm SHA256
```

On Windows, compare the printed hash with the matching line of `SHA256SUMS`. The release binaries are built by the public workflow `.github/workflows/release.yml` from the tagged commit.

## Check where a binary comes from

Each binary and `SHA256SUMS` carry a GitHub build provenance attestation made by the release workflow. With the [GitHub CLI](https://cli.github.com):

```sh
gh attestation verify basalt-<version>-<target> --repo QuantuLabs/basalt
```

It shows the workflow, commit and tag that built the file.

## What the client checks about the network

`basalt` checks the genesis hash of the network. On mainnet it compares the program bytes with the digest it was built with, once per command before it asks; on devnet and local networks it checks that an account exists at the program address. It takes balances, rent and simulation results from the RPC endpoint you give it. Until the final release removes it, the upgrade authority can upgrade the program.

## Build it yourself

Install Rust with [rustup](https://rustup.rs), then build (the file `cli/rust-toolchain.toml` pins Rust 1.98.0; rustup fetches it on the first build):

```sh
git clone https://github.com/QuantuLabs/basalt.git
cd basalt/cli
cargo build --release --locked -p basalt
```

The binary lands in `cli/target/release/basalt` (`basalt.exe` on Windows). Copy it anywhere on your `PATH`.

## Cutting a release (maintainers)

Versions follow 1.0.0, 1.0.1, 1.1.0.

1. Set `version` in `cli/app/Cargo.toml` and run `cargo update -p basalt` in `cli/` so `cli/Cargo.lock` carries the new version.
2. Commit: `git commit -am "Release 1.0.1"` and push to `main`.
3. Tag and push the tag: `git tag v1.0.1 && git push origin v1.0.1`.

The release workflow runs only on such a tag. It fails if the tag differs from the `Cargo.toml` version, if the tagged commit is not on `main`, if the client tests fail, or if any platform fails to build. Otherwise it creates a draft release with the five binaries, the three zips, `SHA256SUMS` and generated notes; publish the draft by hand on GitHub.
