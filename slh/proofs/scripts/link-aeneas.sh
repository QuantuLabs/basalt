#!/usr/bin/env bash
# Links vendor/aeneas-lean, the path of the `aeneas` package in lakefile.toml, to the given
# directory: `backends/lean` of the Aeneas release nightly-2026.11.25-fb44cb4. Refuses a directory
# whose sources (every `.lean` file outside `.lake`, `lake-manifest.json`, `lean-toolchain`) do
# not have the digest of that release, and a real directory already at vendor/aeneas-lean; checks
# the link it made.
cd "$(dirname "$0")/.." || exit 2
want=74e8db1e0d1479de100f7daf2b7e0f9c35c6b6317c9fae3b3a70664425cdb07e
check_only=0
if [[ $# == 1 && $1 == --check ]]; then
  check_only=1
  set -- vendor/aeneas-lean
fi
[ $# -eq 1 ] && [ -f "$1/Aeneas.lean" ] && [ -f "$1/lakefile.lean" ] || {
  echo 'usage: scripts/link-aeneas.sh "$AENEAS/backends/lean"'; exit 2; }
src=$(cd "$1" && pwd -P)
got=$(cd "$src" && find . \( -name '*.lean' -o -name lake-manifest.json -o -name lean-toolchain \) \
  -not -path './.lake/*' | LC_ALL=C sort | while IFS= read -r f; do shasum -a 256 "$f"; done |
  shasum -a 256 | cut -d' ' -f1)
[ "$got" = "$want" ] || {
  echo "$src: sources differ from the release nightly-2026.11.25-fb44cb4 (digest $got)"; exit 1; }
(( check_only )) && exit 0
[ -e vendor/aeneas-lean ] && [ ! -L vendor/aeneas-lean ] && {
  echo "vendor/aeneas-lean is a real file or directory: remove it first"; exit 1; }
mkdir -p vendor && ln -sfn "$src" vendor/aeneas-lean || exit 1
[ "$(readlink vendor/aeneas-lean)" = "$src" ] || { echo "vendor/aeneas-lean: link not made"; exit 1; }
echo "vendor/aeneas-lean -> $src"
