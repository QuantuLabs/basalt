#!/usr/bin/env bash
set -euo pipefail

if ! { (( $# == 0 )) || { (( $# == 2 )) && [[ $1 == --check ]]; }; }; then
  echo "Usage: $0 [--check FILE]" >&2
  exit 2
fi

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
bash "$repo/scripts/build.sh" --wallet >&2
elf="${CARGO_TARGET_DIR:-"$repo/target"}/wallet/basalt.so"
digest="$(shasum -a 256 "$elf" | cut -d' ' -f1)  $(wc -c < "$elf" | tr -d ' ')"
echo "$digest"
if (( $# == 2 )) && [[ $digest != "$(cat "$2")" ]]; then
  echo "basalt.so differs from $2: $(cat "$2")" >&2
  exit 1
fi
