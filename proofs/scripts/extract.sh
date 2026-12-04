#!/usr/bin/env bash
# Translate the Rust library and compare the resulting module byte for byte.
set -euo pipefail

proofs=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:---check}
case "$mode" in --check|--write) ;; *) echo "usage: $0 [--check|--write]" >&2; exit 2 ;; esac
if [[ -n ${AENEAS_BIN:-} ]]; then export PATH="$AENEAS_BIN:$PATH"; fi
[[ $(aeneas -version) == 'aeneas nightly-2026.11.25-fb44cb4' ]]
[[ $(charon version) == '0.1.324 (695be3d6292e988eedd8afcb7a709146a0ff4f01)' ]]
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export CARGO_NET_OFFLINE=true
export LC_ALL=C

mkdir -p "$proofs/target"
work=$(mktemp -d "$proofs/target/extraction.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export CARGO_TARGET_DIR="$work/target"
roots=()
for item in withdraw authorize claim execute held meta meta_flags uniform refund \
            decode encode MAGIC WALLET_CONTEXT MAX_CPI_ACCOUNTS withdraw_message plan_message pay_message execute_header; do
  roots+=(--start-from "crate::$item")
done
cd "$proofs/../core"
charon cargo --preset=aeneas --sysroot default "${roots[@]}" \
  --dest-file "$work/basalt_core.llbc" -- --offline --locked --lib
aeneas -backend lean -abort-on-error -warnings-as-errors -no-progress-bar \
  -dest "$work" "$work/basalt_core.llbc"

case "$mode" in
  --write) cp "$work/BasaltCore.lean" "$proofs/BasaltCore.lean" ;;
  --check) diff -u "$proofs/BasaltCore.lean" "$work/BasaltCore.lean"
           echo 'BasaltCore.lean matches the fresh Rust extraction.' ;;
esac
