#!/bin/sh
# Usage: run-parity.sh CORPUS C_SOURCE_DIR SCRATCH_DIR
set -eu
ROOT=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
: "${1:?supply corpus TSV}" "${2:?supply C source directory}" "${3:?supply scratch directory}"
export PARITY_CORPUS=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
BASE=$(CDPATH= cd -- "$2" && pwd)
mkdir -p "$3"
STATE=$(CDPATH= cd -- "$3" && pwd)
OPENSSL_PREFIX=${OPENSSL_PREFIX:-/opt/homebrew/opt/openssl@3}
export CARGO_TARGET_DIR="$STATE/target"
export PARITY_JOURNAL="$STATE/PROGRESS.md"
printf '%s\n' "$$" > "$STATE/pid"
trap 's=$?; printf "%s\n" "$s" > "$STATE/exit-code"; date -u "+%Y-%m-%dT%H:%M:%SZ exit=$s" >> "$PARITY_JOURNAL"' EXIT
printf '%s compile C/OpenSSL oracle\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$PARITY_JOURNAL"
cc -O3 -std=c99 -Wall -Wextra -Werror -I"$OPENSSL_PREFIX/include" -c "$BASE/src/qsign.c" -o "$STATE/qsign.o"
cc -O3 -std=c99 -Wall -Wextra -Werror -I"$OPENSSL_PREFIX/include" -c "$BASE/src/host_sha.c" -o "$STATE/host_sha.o"
cd "$ROOT"
cargo rustc --offline --locked --manifest-path slh/Cargo.toml --test parity --features host-tests --release --message-format=json -- -C "link-arg=$STATE/qsign.o" -C "link-arg=$STATE/host_sha.o" -C "link-arg=-L$OPENSSL_PREFIX/lib" -C link-arg=-lcrypto > "$STATE/cargo-artifacts.jsonl"
BIN=$(python3 - "$STATE/cargo-artifacts.jsonl" <<'PY'
import json, sys
artifacts = [json.loads(line) for line in open(sys.argv[1])]
paths = [a['executable'] for a in artifacts if a.get('reason') == 'compiler-artifact' and a.get('target', {}).get('name') == 'parity' and a.get('executable')]
assert len(paths) == 1, paths
print(paths[0])
PY
)
"$BIN" --nocapture --test-threads=1
