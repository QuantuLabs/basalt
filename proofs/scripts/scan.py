#!/usr/bin/env python3
"""Conservative source gate; inventory every owned Lean file, including gate tools."""
import os
import pathlib
import json
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]


VERIFIER = ROOT.parent / 'slh' / 'proofs'
sys.path.insert(0, str(VERIFIER / 'scripts'))
from source_gate import code, import_only_facade, is_module, source_violations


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
    paths.append(VERIFIER / 'scripts' / 'Audit.lean.in')
    for path in paths:
        raw = path.read_text()
        bad = source_violations(raw, verifier=path.is_relative_to(VERIFIER))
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
