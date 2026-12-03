#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
export NO_DNA=1
export PQS_LLVM_BIN="${PQS_LLVM_BIN:-${HOME}/.cache/solana/v1.57/platform-tools/llvm/bin}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${repo}/target/sbf}"

cd "$repo"
"${PQS_CARGO_BUILD_SBF:-cargo-build-sbf}" \
  --tools-version v1.57 --skip-tools-install --arch v3 --offline \
  --sbf-out-dir "$repo/target/deploy" -- --locked
"$PQS_LLVM_BIN/llvm-readelf" -h "$repo/target/deploy/pqs_svm.so"
