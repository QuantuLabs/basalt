#!/usr/bin/env python3
"""Conservative source gate; inventory every owned Lean file, including gate tools."""
import pathlib
import json
import subprocess
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
FORBIDDEN = set('sorry admit axiom unsafe partial opaque native_decide bv_decide stop exit implemented_by extern skipKernelTC ofReduceBool ofReduceNat sorryAx'.split())


def files():
    return sorted(p for p in ROOT.rglob('*.lean')
                  if p.relative_to(ROOT).parts[0] not in {'.lake', 'vendor', '.git'})


def code(text):
    # Nested comments are omitted; string contents remain visible to avoid interpolation gaps.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            start = i
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            if i == len(text):
                raise ValueError('unterminated string')
            i += 1; out.append(text[start:i])
        else:
            out.append(text[i]); i += 1
    if depth:
        raise ValueError('unterminated comment')
    return ''.join(out)


def modules():
    return [str(p.relative_to(ROOT).with_suffix('')).replace('/', '.') for p in files()
            if p != ROOT / 'scripts' / 'Audit.lean']


def dependencies():
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    for pkg in manifest['packages']:
        if pkg['type'] == 'git':
            directory = ROOT / manifest['packagesDir'] / pkg['name']
            got = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
            if got != pkg['rev']:
                raise ValueError('dependency revision mismatch: ' + pkg['name'])
            dirty = subprocess.check_output(['git', '-C', str(directory), 'status', '--porcelain', '--untracked-files=no'], text=True)
            if dirty:
                raise ValueError('modified dependency sources: ' + pkg['name'])
        elif pkg['type'] == 'path' and pkg['name'] == 'aeneas':
            subprocess.run(['zsh', str(ROOT / 'scripts/link-aeneas.sh'), str((ROOT / pkg['dir']).resolve())], check=True)
        else:
            raise ValueError('unexpected dependency type: ' + pkg['name'])
    print('dependency source pins verified')


def main():
    if sys.argv[1:] == ['--dependencies']:
        return dependencies()
    if sys.argv[1:] == ['--modules']:
        return print('\n'.join(modules()))
    if len(sys.argv) != 1:
        raise ValueError('usage: scan.py [--dependencies|--modules]')
    paths = files()
    if not paths:
        raise ValueError('no Lean sources')
    errors = []
    for path in paths:
        src = code(path.read_text())
        words = set(re.findall(r'[\w]+', src))
        bad = sorted(words & FORBIDDEN)
        if re.search(r'\+\s*native\b|native\s*:=\s*true', src):
            bad.append('native evaluation')
        if bad:
            errors.append(f'{path.relative_to(ROOT)}: {", ".join(bad)}')
    if errors:
        raise ValueError('\n'.join(errors))
    print(f'source gate: {len(paths)} files, {len(modules())} modules')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
