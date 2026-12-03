#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$repo"
out="${CARGO_TARGET_DIR:-"$repo/target"}"
bash scripts/build.sh >&2
export BASALT_MEASUREMENTS="${BASALT_MEASUREMENTS:-$repo/demo/measurements.jsonl}"
exec "$out/demo/debug/basalt-demo" "$out/wallet/basalt.so" \
  "${BASALT_MPL_CORE_FIXTURE:-$out/fixtures/mpl_core.so}" "$out/probe/basalt_probe.so"
