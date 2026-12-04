#!/usr/bin/env bash
# The bootstrap installs the pinned inputs. This gate uses them offline.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1
export npm_config_offline=true npm_config_ignore_scripts=true
python3 scripts/lint.py
shasum -a 256 -c scripts/shell.sha256
python3 scripts/scan.py
python3 scripts/scan.py --dependencies
bash scripts/extract.sh --check
if [[ -n ${AENEAS_BIN:-} ]]; then export PATH="$AENEAS_BIN:$PATH"; fi
verifier_extract=$(mktemp -d "$PWD/target/verifier.XXXXXXXX")
trap 'rm -rf "$verifier_extract"' EXIT
bash ../slh/proofs/scripts/extract.sh --check "$verifier_extract"
mkdir -p .lake/audit
python3 scripts/scan.py --modules > .lake/audit/modules.txt
targets=()
while IFS= read -r mod; do targets+=("+$mod:olean"); done < .lake/audit/modules.txt
while IFS= read -r mod; do targets+=("+$mod:olean"); done < <(
  grep -rhoE '^import Mathlib\.[A-Za-z0-9_.]+' ../proofs-runtime/RuntimeBridge | cut -d' ' -f2 | sort -u)
[[ ${#targets[@]} -gt 0 ]]
lake --no-cache --fail-fast -KerrorOnBuild="Expected the pinned ProofWidgets assets" build "${targets[@]}"
bash scripts/axioms.sh
