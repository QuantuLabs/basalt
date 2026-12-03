#!/usr/bin/env bash
set -euo pipefail

if (( $# != 0 )); then
  echo "Usage: $0" >&2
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
CARGO_TARGET_DIR="$wallet_out" "$builder" \
  --manifest-path program/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$wallet_out" -- --locked

probe_out="$out/probe"
CARGO_TARGET_DIR="$probe_out" "$builder" \
  --manifest-path demo/src/probe/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$probe_out" -- --locked

CARGO_TARGET_DIR="$out/demo" cargo build --offline --locked --manifest-path demo/Cargo.toml
