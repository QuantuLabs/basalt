#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/audit
python3 - "$@" <<'PY'
import pathlib, re, subprocess, sys
sys.path.insert(0, 'scripts')
from scan import VERIFIER, code, module_sources

sources = module_sources()
selected = sys.argv[1:] or sorted(sources)
if not selected or not set(selected).issubset(sources):
    raise SystemExit('missing proof modules in audit inventory')
body = pathlib.Path('scripts/Audit.lean').read_text()
groups = {'Module': [], 'Plain': []}
for name in selected:
    source = code(sources[name].read_text())
    lines = [line.strip() for line in source.splitlines() if line.strip()]
    imports = r'(?:public )?import (?:all )?[A-Za-z_][A-Za-z0-9_.]*'
    if (sources[name].is_relative_to(VERIFIER) and any(re.fullmatch(imports, line) for line in lines)
            and all(line == 'module' or re.fullmatch(imports, line) for line in lines)):
        print(f'IMPORTS ONLY {name}: no declarations', flush=True)
        continue
    first = source.lstrip().split(None, 1)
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
