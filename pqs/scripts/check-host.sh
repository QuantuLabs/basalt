#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$repo"
: "${1:?pass one or more TSV corpora}"
state="${PQS_HOST_STATE:-$repo/target/host-check}"
mkdir -p "$state"
scratch=$(mktemp -d "$state/run.XXXXXXXX")
export TMPDIR="$scratch"
read -r -a crypto <<< "$(pkg-config --cflags --libs libcrypto)"

"${CC:-clang}" -std=c99 -O2 -Wall -Wextra -Werror -fPIC -shared \
  src/qsign.c src/host_sha.c "${crypto[@]}" -o "$scratch/host.so"
python3 -B tests/host_test.py --library "$scratch/host.so" --corpus "$@"

"${CC:-clang}" -std=c99 -O2 -Wall -Wextra -Werror -Isrc \
  src/qsign.c tests/hash_bound.c -o "$scratch/hash-bound"
"$scratch/hash-bound"
printf 'Hash-work bound and sticky syscall failure: PASS\n'

PYTHONPATH="$repo/tests" python3 -B - "$scratch" "$@" <<'PY'
import sys
from pathlib import Path
from host_test import read_cases

seeds = Path(sys.argv[1]) / "seeds"
seeds.mkdir()
cases = (case for path in sys.argv[2:] for case in read_cases(Path(path)))
for index, (_, _, key, context, msg, sig) in enumerate(cases):
    (seeds / str(index)).write_bytes(key + bytes([len(context)]) + context + sig + msg)
PY

"${CC:-clang}" -std=c99 -O1 -g -Wall -Wextra -Werror -Isrc \
  -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
  src/qsign.c src/host_sha.c tests/fuzz.c "${crypto[@]}" \
  -o "$scratch/fuzz"
"$scratch/fuzz" -runs="${PQS_FUZZ_RUNS:-5000}" -seed=205 -max_len=8401 \
  -artifact_prefix="$scratch/" "$scratch/seeds"
