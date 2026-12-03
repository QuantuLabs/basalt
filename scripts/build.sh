#!/usr/bin/env bash
set -euo pipefail

features=()
profile=local
case "${1:-}" in
  "") ;;
  --devnet) profile=devnet; features=(--features devnet) ;;
  *) echo "Usage: $0 [--devnet]" >&2; exit 2 ;;
esac
if (( $# > 1 )); then
  echo "Usage: $0 [--devnet]" >&2
  exit 2
fi

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
builder="${PQS_CARGO_BUILD_SBF:-cargo-build-sbf}"
export NO_DNA=1
cd "$repo"

CARGO_TARGET_DIR="$repo/pqs/target/sbf" bash pqs/scripts/build-sbf.sh

wallet_out="$repo/target/wallet"
wallet_cache="$wallet_out"
stager_out="$repo/target/stager"
stager_cache="$stager_out"
if [[ "$profile" == devnet ]]; then
  wallet_out="$repo/target/devnet"
  stager_out="$wallet_out"
  wallet_cache="$wallet_out/wallet"
  stager_cache="$wallet_out/stager"
  mkdir -p "$wallet_out"
  cp "$repo/pqs/target/deploy/pqs_svm.so" "$wallet_out/pqs_svm.so"
fi

CARGO_TARGET_DIR="$wallet_cache" "$builder" \
  --manifest-path program/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$wallet_out" -- --locked ${features[@]+"${features[@]}"}

CARGO_TARGET_DIR="$stager_cache" "$builder" \
  --manifest-path demo/stager/Cargo.toml --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$stager_out" -- --locked ${features[@]+"${features[@]}"}

if [[ "$profile" == local ]]; then
  CARGO_TARGET_DIR="$repo/target/demo" \
    cargo build --offline --locked --manifest-path demo/Cargo.toml
fi
