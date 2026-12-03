#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$repo"
bash scripts/build.sh >&2
exec target/demo/debug/basalt-demo \
  target/wallet/basalt.so \
  pqs/target/deploy/pqs_svm.so \
  target/stager/pqs_bench_transport.so \
  client/wallet.py
