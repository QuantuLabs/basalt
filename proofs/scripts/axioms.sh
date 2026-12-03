#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/audit
python3 - "$@" <<'PY'
import pathlib, subprocess, sys
sys.path.insert(0, 'scripts')
from scan import code, modules

selected = sys.argv[1:] or modules()
if not selected or not set(selected).issubset(modules()):
    raise SystemExit('missing proof modules in audit inventory')
body = pathlib.Path('scripts/Audit.lean').read_text()
groups = {'Module': [], 'Plain': []}
for name in selected:
    source = pathlib.Path(*name.split('.')).with_suffix('.lean').read_text()
    first = code(source).lstrip().split(None, 1)
    groups['Module' if first[:1] == ['module'] else 'Plain'].append(name)
for name, members in groups.items():
    if not members:
        continue
    modern = name == 'Module'
    imports = ''.join(('import all ' if modern else 'import ') + m + '\n' for m in members)
    text = ('module\npublic meta import Lean\n' if modern else 'import Lean\n') + imports + body
    path = pathlib.Path('.lake/audit') / (name + '.lean')
    path.write_text(text + '\naudit_owned "' + ' '.join(members) + '"\n')
    subprocess.run(['lake', '--no-cache', 'env', 'lean', '-DwarningAsError=true', '-M8192',
                    '-j1', str(path)], check=True)
PY
