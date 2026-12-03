#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
builder="${PQS_CARGO_BUILD_SBF:-cargo-build-sbf}"
export NO_DNA=1
cd "$repo"

CARGO_TARGET_DIR="$repo/pqs/target/sbf" bash pqs/scripts/build-sbf.sh

CARGO_TARGET_DIR="$repo/target/wallet" "$builder" \
  --manifest-path program/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$repo/target/wallet" -- --locked

CARGO_TARGET_DIR="$repo/target/stager" "$builder" \
  --manifest-path demo/stager/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$repo/target/stager" -- --locked

CARGO_TARGET_DIR="$repo/target/demo" \
  cargo build --offline --locked --manifest-path demo/Cargo.toml
