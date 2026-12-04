#!/usr/bin/env python3
"""Conservative source gate; inventory every owned Lean file, including gate tools."""
import os
import pathlib
import runpy
import json
import subprocess
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
FORBIDDEN = set('sorry admit axiom unsafe partial opaque native_decide bv_decide stop exit implemented_by extern skipKernelTC ofReduceBool ofReduceNat sorryAx'.split())


VERIFIER = ROOT.parent / 'slh' / 'proofs'


def files():
    for root in (ROOT, VERIFIER):
        for folder, dirs, names in os.walk(root):
            dirs[:] = sorted(d for d in dirs if d not in {'.lake', 'vendor', '.git', 'target'})
            for name in sorted(names):
                if name.endswith('.lean'):
                    yield pathlib.Path(folder) / name


def module_sources():
    out = {}
    for path in files():
        if path == ROOT / 'scripts' / 'Audit.lean':
            continue
        root = ROOT if path.is_relative_to(ROOT) else VERIFIER
        name = '.'.join(path.relative_to(root).with_suffix('').parts)
        if name in out:
            raise ValueError(f'duplicate module {name}')
        out[name] = path
    return out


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
    return sorted(module_sources())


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
            subprocess.run(['bash', str(ROOT / 'scripts/link-aeneas.sh'), str((ROOT / pkg['dir']).resolve())], check=True)
        elif (pkg['type'] == 'path' and pkg['name'] == '«basalt-slh-proofs»'
              and (ROOT / pkg['dir']).resolve() == VERIFIER.resolve()):
            if not (VERIFIER / 'Slh' / 'Correctness.lean').is_file():
                raise ValueError('missing receipt soundness source in the verifier project')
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
    paths = list(files())
    if not paths:
        raise ValueError('no Lean sources')
    errors = []
    verifier_forbidden = runpy.run_path(str(VERIFIER / 'scripts' / 'check.py'))['FORBIDDEN']
    for path in paths:
        raw = path.read_text()
        src = code(raw)
        words = set(re.findall(r'[\w]+', src))
        bad = set()
        if path.is_relative_to(VERIFIER):
            # The verifier uses stop as a local pattern name. Only a command can end a file.
            words -= {'stop', 'exit'}
            if re.search(r'(?:#\s*|^\s*)(?:stop|exit)\b', src, re.MULTILINE):
                bad.add('early termination')
            bad.update(m.group() for m in verifier_forbidden.finditer(raw))
        bad.update(words & FORBIDDEN)
        if re.search(r'\+\s*native\b|native\s*:=\s*true', src):
            bad.add('native evaluation')
        if re.search(r'warningAsError\s+false\b', src):
            bad.add('warnings disabled')
        if bad:
            errors.append(f'{path.relative_to(ROOT.parent)}: {", ".join(sorted(bad))}')
    if errors:
        raise ValueError('\n'.join(errors))
    print(f'source gate: {len(paths)} files, {len(modules())} modules')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
