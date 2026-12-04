#!/usr/bin/env bash
# Ubuntu bootstrap; network reads occur only here, never in check.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RUNNER_TEMP:?set RUNNER_TEMP to a disposable tool directory}"
[[ $(cat lean-toolchain) == leanprover/lean4:v4.36.0 ]]
fetch() {
  curl --proto '=https' --tlsv1.2 --connect-timeout 30 --max-time 600 --fail --silent --show-error --location "$1" -o "$2"
  printf '%s  %s\n' "$3" "$2" | sha256sum --check
}
export MATHLIB_NO_CACHE_ON_UPDATE=1
mkdir -p "$RUNNER_TEMP/lean" "$RUNNER_TEMP/aeneas"
fetch https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst \
  "$RUNNER_TEMP/lean.tar.zst" 2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
tar --zstd -xf "$RUNNER_TEMP/lean.tar.zst" --strip-components=1 -C "$RUNNER_TEMP/lean"
rm "$RUNNER_TEMP/lean.tar.zst"
fetch https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.11.25-fb44cb4/aeneas-linux-x86_64.tar.gz \
  "$RUNNER_TEMP/aeneas.tar.gz" 5d67d93ed92c50f9d0206c96b437b48d59281c42b8a088512faa1326199d6b40
tar -xzf "$RUNNER_TEMP/aeneas.tar.gz" -C "$RUNNER_TEMP/aeneas"
rm "$RUNNER_TEMP/aeneas.tar.gz"
aeneas_dir=$(dirname "$(find "$RUNNER_TEMP/aeneas" -type f -name aeneas -print -quit)")
export PATH="$RUNNER_TEMP/lean/bin:$aeneas_dir:$PATH"
bash scripts/link-aeneas.sh "$aeneas_dir/backends/lean"
# rustup installs from a local mirror: the dated manifest and each component it names, checked here.
rust_dist="$RUNNER_TEMP/rust-dist/dist/2026-09-17"
mkdir -p "$rust_dist"
fetch https://static.rust-lang.org/dist/2026-09-17/channel-rust-nightly.toml "$rust_dist/channel-rust-nightly.toml" \
  9cec46bc6224bd0ff346b0a01a951ba07f9ccb806f89842b897a5a182d0aaccd
python3 - "$rust_dist/channel-rust-nightly.toml" <<'PYRUST' | while read -r url hash; do fetch "$url" "$rust_dist/${url##*/}" "$hash"; done
import sys, tomllib
packages = tomllib.load(open(sys.argv[1], 'rb'))['pkg']
for name in ('rustc', 'cargo', 'rust-std', 'rust-src', 'rustc-dev', 'llvm-tools-preview'):
    targets = packages[name]['target']
    entry = targets.get('x86_64-unknown-linux-gnu') or targets['*']
    print(entry['xz_url'], entry['xz_hash'])
PYRUST
(cd "$rust_dist" && sha256sum channel-rust-nightly.toml > channel-rust-nightly.toml.sha256)
rustup set auto-self-update disable
RUSTUP_DIST_SERVER="file://$RUNNER_TEMP/rust-dist" timeout 900 rustup toolchain install nightly-2026-09-17 \
  --profile minimal --component rust-src --component rustc-dev --component llvm-tools
rm -r "$RUNNER_TEMP/rust-dist"
cargo +nightly-2026-09-17 fetch --locked --manifest-path ../slh/Cargo.toml
cargo +nightly-2026-09-17 fetch --locked --manifest-path ../program/Cargo.toml
# Fetch only manifest-pinned source commits; never invoke package update hooks.
python3 - <<'PYDEPS'
import json, re, subprocess
from pathlib import Path
manifest = json.loads(Path('lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib') == 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
for pkg in manifest['packages']:
    if pkg['type'] != 'git':
        continue
    assert re.fullmatch(r'[A-Za-z0-9_-]+', pkg['name'])
    assert re.fullmatch(r'[0-9a-f]{40}', pkg['rev'])
    assert pkg['url'].startswith('https://github.com/')
    directory = Path(manifest['packagesDir']) / pkg['name']
    if not directory.exists():
        directory.mkdir(parents=True)
        subprocess.run(['git', 'init', str(directory)], check=True)
        subprocess.run(['git', '-C', str(directory), 'remote', 'add', 'origin', pkg['url']], check=True)
        subprocess.run(['git', '-C', str(directory), '-c', 'fetch.fsckObjects=true', 'fetch', '--depth=1', 'origin', pkg['rev']], check=True, timeout=300)
        subprocess.run(['git', '-C', str(directory), 'checkout', '--detach', pkg['rev']], check=True)
PYDEPS
# ProofWidgets commits its JavaScript and Lake traces at the pinned Git revision.

# No Lake build here: check.sh owns the single source build graph.
if [[ -n ${GITHUB_PATH:-} ]]; then
  printf '%s\n' "$RUNNER_TEMP/lean/bin" "$aeneas_dir" >> "$GITHUB_PATH"
fi
