#!/usr/bin/env bash
# Usage: extract.sh --check|--write SCRATCH
set -euo pipefail
proofs=$(cd "$(dirname "$0")/.." && pwd)
case "${1:-}" in --check|--write) ;; *) echo "usage: $0 --check|--write SCRATCH" >&2; exit 2 ;; esac
mkdir -p "${2:?supply a scratch directory}"
scratch=$(cd "$2" && pwd)
export CARGO_TARGET_DIR="$scratch/target" CARGO_NET_OFFLINE=true LC_ALL=C
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
[[ $(charon version) == '0.1.324 (695be3d6292e988eedd8afcb7a709146a0ff4f01)' ]]
[[ $(aeneas -version) == 'aeneas nightly-2026.11.25-fb44cb4' ]]
cd "$proofs/.."
source_snapshot() {
  python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
files = [Path('Cargo.toml'), Path('Cargo.lock'), *Path('src').rglob('*.rs')]
if Path('build.rs').exists():
    files.append(Path('build.rs'))
for p in sorted(files):
    print(sha256(p.read_bytes()).hexdigest(), p.as_posix(), sep='  ')
PY
}
source_snapshot > "$scratch/source-before.sha256"
if [[ $1 == --check ]]; then
  cmp "$scratch/source-before.sha256" "$proofs/scripts/source.sha256"
fi
charon cargo --preset=aeneas --sysroot default --start-from-pub --opaque crate::hash::sha256 \
  --dest-file "$scratch/basalt_slh.llbc" -- --offline --locked --lib
aeneas -backend lean -abort-on-error -warnings-as-errors -no-progress-bar -split-files \
  -dest "$scratch" "$scratch/basalt_slh.llbc"
python3 - "$scratch" <<'PY'
from pathlib import Path
import re, sys
d = Path(sys.argv[1])
decls = re.findall(r'^(?:axiom|opaque)\s+(.*)', (d/'FunsExternal_Template.lean').read_text(), re.M)
expected = ['hash.sha256 : Slice Std.U8 → Result (Array Std.U8 32#usize)']
if decls != expected:
    raise SystemExit(f'unexpected external signature(s): {decls}')
# Make the external hash parameter available without changing any translated body.
f = d/'Funs.lean'
src = f.read_text()
needle = '\nnamespace basalt_slh\n'
if src.count(needle) != 1:
    raise SystemExit('unexpected generated namespace')
f.write_text(src.replace(needle, needle+'\nset_option linter.concreteInstances false\nvariable [Slh.HashModel]\n'))
PY
source_snapshot > "$scratch/source-after.sha256"
cmp "$scratch/source-before.sha256" "$scratch/source-after.sha256"
for name in Funs Types; do
  if [[ $1 == --write ]]; then cp "$scratch/$name.lean" "$proofs/BasaltSlh/$name.lean"
  else cmp "$scratch/$name.lean" "$proofs/BasaltSlh/$name.lean"; fi
done
if [[ $1 == --write ]]; then cp "$scratch/source-after.sha256" "$proofs/scripts/source.sha256"; fi
