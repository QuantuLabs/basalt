#!/usr/bin/env bash
set -euo pipefail

if (( $# > 1 )) || [[ $# == 1 && $1 != --wallet ]]; then
  echo "Usage: $0 [--wallet]" >&2
  exit 2
fi

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
builder="${PQS_CARGO_BUILD_SBF:-cargo-build-sbf}"
export NO_DNA=1
cd "$repo"

out="${CARGO_TARGET_DIR:-"$repo/target"}"
mkdir -p "$out"
out=$(cd -- "$out" && pwd -P)
wallet_out="$out/wallet"
src="$out/wallet-src"
rm -rf "$src"
mkdir -p "$src"
for crate in program core slh; do
  mkdir "$src/$crate"
  cp -R "$crate/Cargo.toml" "$crate/src" "$src/$crate/"
done
cp -R slh/tests "$src/slh/"
cp program/Cargo.lock "$src/Cargo.lock"
{
  printf '[workspace]\nmembers = ["program", "core", "slh"]\nresolver = "2"\n\n'
  sed -n '/^\[profile.release\]/,/^$/p' program/Cargo.toml
} > "$src/Cargo.toml"
export CARGO_HOME=$(cd -- "${CARGO_HOME:-"$HOME/.cargo"}" && pwd -P)
registry="$CARGO_HOME/registry/src"
export RUSTFLAGS="--remap-path-prefix=$registry=/cargo-registry --remap-path-prefix=$src=/basalt"
(cd "$src" && CARGO_TARGET_DIR="$wallet_out" "$builder" \
  --manifest-path program/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$wallet_out" -- --locked)
unset RUSTFLAGS
(( $# == 0 )) || exit 0

probe_out="$out/probe"
CARGO_TARGET_DIR="$probe_out" "$builder" \
  --manifest-path demo/src/probe/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$probe_out" -- --locked

CARGO_TARGET_DIR="$out/demo" cargo build --offline --locked --manifest-path demo/Cargo.toml
