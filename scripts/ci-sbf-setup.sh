#!/usr/bin/env bash
# Ubuntu bootstrap for the wallet ELF build; network reads occur only here.
set -euo pipefail
: "${RUNNER_TEMP:?set RUNNER_TEMP to a disposable tool directory}"
fetch() {
  curl --proto '=https' --tlsv1.2 --connect-timeout 30 --max-time 900 --fail --silent --show-error --location "$1" -o "$2"
  printf '%s  %s\n' "$3" "$2" | sha256sum --check
}
fetch https://github.com/anza-xyz/agave/releases/download/v4.2.0/solana-release-x86_64-unknown-linux-gnu.tar.bz2 \
  "$RUNNER_TEMP/agave.tar.bz2" 1f5eb13bcf3694dbd3cf634602aee5edcf8eab519acac75778391c979c3002b0
tar -xjf "$RUNNER_TEMP/agave.tar.bz2" -C "$RUNNER_TEMP" solana-release/bin/cargo-build-sbf
rm "$RUNNER_TEMP/agave.tar.bz2"
tools="$HOME/.cache/solana/v1.57/platform-tools"
mkdir -p "$tools"
fetch https://github.com/anza-xyz/platform-tools/releases/download/v1.57/platform-tools-linux-x86_64.tar.bz2 \
  "$RUNNER_TEMP/platform-tools.tar.bz2" b0f7af104adf726fff2a6a09ea2eb2f2d2965c92295f4d7388c08d140e0c2b00
tar -xjf "$RUNNER_TEMP/platform-tools.tar.bz2" -C "$tools"
rm "$RUNNER_TEMP/platform-tools.tar.bz2"
rustup toolchain link 1.95.0-sbpf-solana-v1.57 "$tools/rust"
"$tools/rust/bin/rustc" --version
builder=$("$RUNNER_TEMP/solana-release/bin/cargo-build-sbf" --version | head -1)
if [[ $builder != "cargo-build-sbf 4.2.0" ]]; then
  echo "unexpected builder: $builder" >&2
  exit 1
fi
cargo fetch --locked --manifest-path program/Cargo.toml
if [[ -n ${GITHUB_PATH:-} ]]; then
  printf '%s\n' "$RUNNER_TEMP/solana-release/bin" >> "$GITHUB_PATH"
fi
