#!/bin/sh
set -eu

main() {
  repo=QuantuLabs/basalt
  dir=${BASALT_INSTALL_DIR:-$HOME/.local/bin}

  fail() { echo "basalt install: $*" >&2; exit 1; }

  case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) target=aarch64-apple-darwin ;;
    Darwin-x86_64) target=x86_64-apple-darwin ;;
    Linux-x86_64) target=x86_64-unknown-linux-musl ;;
    Linux-aarch64 | Linux-arm64) target=aarch64-unknown-linux-musl ;;
    *) fail "no prebuilt binary for $(uname -s) $(uname -m); build from source (docs/INSTALL.md)" ;;
  esac

  if command -v curl >/dev/null 2>&1; then
    get() {
      case "$1" in
        https://*) curl --proto '=https' --tlsv1.2 -fsSL "$1" -o "$2" ;;
        *) curl -fsSL "$1" -o "$2" ;;
      esac
    }
    latest() { curl --proto '=https' --tlsv1.2 -fsSLI -o /dev/null -w '%{url_effective}' "$1"; }
  elif command -v wget >/dev/null 2>&1; then
    get() { wget -q "$1" -O "$2"; }
    latest() { wget -q --max-redirect=5 -S -O /dev/null "$1" 2>&1 | sed -n 's/^ *[Ll]ocation: *//p' | tail -n 1; }
  else
    fail "curl or wget is required"
  fi

  if command -v sha256sum >/dev/null 2>&1; then
    sha256() { sha256sum "$1" | cut -d ' ' -f 1; }
  elif command -v shasum >/dev/null 2>&1; then
    sha256() { shasum -a 256 "$1" | cut -d ' ' -f 1; }
  else
    fail "sha256sum or shasum is required"
  fi

  version=${BASALT_VERSION:-}
  if [ -z "$version" ]; then
    url=$(latest "https://github.com/$repo/releases/latest") || fail "cannot find the latest release"
    version=${url##*/}
  fi
  version=${version#v}
  case "$version" in
    "" | *[!0-9.]* | .* | *. | *..*) fail "cannot read a release version from '$version'" ;;
  esac
  [ "$(printf %s "$version" | tr -cd . | wc -c | tr -d ' ')" = 2 ] || fail "cannot read a release version from '$version'"

  base=${BASALT_DOWNLOAD_URL:-https://github.com/$repo/releases/download/v$version}
  case "$base" in
    https://* | http://127.0.0.1:* | http://127.0.0.1/*) ;;
    *) fail "refusing download base '$base': only https:// is accepted" ;;
  esac
  file=basalt-$version-$target
  mkdir -p "$dir"
  dir=$(cd "$dir" && pwd -P)
  tmp=$(mktemp -d "$dir/.basalt-install.XXXXXX")
  trap 'rm -rf "$tmp"' EXIT

  echo "Downloading basalt $version for $target"
  get "$base/$file" "$tmp/basalt" || fail "download failed: $base/$file"
  get "$base/SHA256SUMS" "$tmp/SHA256SUMS" || fail "download failed: $base/SHA256SUMS"

  want=$(awk -v f="$file" '$2 == f || $2 == "*" f { print $1 }' "$tmp/SHA256SUMS")
  [ -n "$want" ] || fail "$file is not listed in SHA256SUMS"
  got=$(sha256 "$tmp/basalt")
  [ "$got" = "$want" ] || fail "checksum mismatch for $file (expected $want, got $got); nothing installed"
  checks="SHA-256 against SHA256SUMS"
  if [ -z "${BASALT_DOWNLOAD_URL:-}" ] && command -v gh >/dev/null 2>&1; then
    gh attestation verify "$tmp/basalt" --repo "$repo" >/dev/null 2>&1 ||
      fail "the GitHub build attestation of $file did not verify (gh must be signed in: gh auth login); nothing installed"
    checks="$checks, GitHub build attestation"
  fi
  echo "Checked: $checks"

  [ ! -e "$dir/basalt" ] || [ -f "$dir/basalt" ] || fail "$dir/basalt exists and is not a regular file; nothing installed"
  chmod 755 "$tmp/basalt"
  mv -f "$tmp/basalt" "$dir/basalt" || fail "cannot replace $dir/basalt; the previous file is unchanged"
  echo "Installed $dir/basalt (sha256 $got)"

  found=$(command -v basalt 2>/dev/null || true)
  case ":$PATH:" in
    *":$dir:"*)
      if [ -n "$found" ] && [ "$found" != "$dir/basalt" ]; then
        echo "Note: 'basalt' on your PATH is $found, not $dir/basalt."
        echo "Put $dir first in your shell profile:"
        echo "  export PATH=\"$dir:\$PATH\""
      fi ;;
    *) echo "Note: $dir is not on your PATH. Add this line to your shell profile:"
       echo "  export PATH=\"$dir:\$PATH\""
       [ -z "$found" ] || echo "Until then, 'basalt' runs $found." ;;
  esac
  echo "Type basalt to open your wallet."
}

main "$@"
