#!/usr/bin/env python3
"""Offline style/index gate for authored wallet and runtime Lean sources.

Usage: python3 proofs/scripts/lint.py [REPOSITORY_ROOT]
External/generated sources are read only to resolve indexed declaration names.
"""
import os
import re
import sys
from collections import deque
from pathlib import Path

COMPONENT = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
NAME = COMPONENT + r'(?:\.' + COMPONENT + r')*'
IDENT = re.compile(NAME)
MODIFIERS = r'(?:(?:private|protected|noncomputable|public|unsafe|partial|nonrec)\s+)*'
DEFINITIONS = {'def', 'abbrev', 'structure', 'class', 'inductive'}
THEOREMS = {'theorem', 'lemma'}
DECLARATIONS = DEFINITIONS | THEOREMS | {'opaque', 'axiom', 'constant', 'instance', 'impl_def'}
COMMAND = re.compile(r'(?:^[ \t]*|(?<=\bin)[ \t]+)(?P<mods>' + MODIFIERS + r')'
                     r'(?P<kind>' + '|'.join(sorted(DECLARATIONS | {'namespace', 'section', 'end', 'set_option'}))
                     + r')\b', re.M)
ARG = re.compile(r'\s+(' + NAME + ')')
OPTION = re.compile(r'\s*(' + NAME + r')\s+(\S+)(\s+in\b)?')
IMPORT = re.compile(r'^[ \t]*(?:(?:public|meta)\s+)*import[ \t]+(?:all[ \t]+)?([^\n]*)', re.M)
EXCLUDED = {'.git', '.lake', 'vendor', 'target', '__pycache__'}
GENERATED = {'proofs/BasaltCore.lean', 'proofs/Basalt/Entry.lean'}


def name_parts(name):
    """Preserve quoted dots within a single Lean name component."""
    return tuple(p[1:-1] if p.startswith('«') else p
                 for p in re.findall(COMPONENT, name))


def qualified(namespace, spelling):
    parts = name_parts(spelling)
    return parts[1:] if parts[:1] == ('_root_',) else namespace + parts


def mask(text):
    """Mask comments, strings and attributes without moving declaration offsets."""
    out, comments = list(text), []
    marks = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»\n]*»', re.S)
    blocks = re.compile(r'/-|-/')
    pos = 0
    while match := marks.search(text, pos):
        start, pos = match.span()
        if match[0] == '/-':
            depth = 1
            for delim in blocks.finditer(text, pos):
                depth += 1 if delim[0] == '/-' else -1
                if depth == 0:
                    pos = delim.end()
                    break
            else:
                raise ValueError('unterminated block comment')
            comments.append((start, pos, text[start:start + 3], text[start:pos]))
        elif match[0].startswith('--'):
            comments.append((start, pos, '--', match[0]))
        elif match[0].startswith('«'):
            continue
        out[start:pos] = re.sub(r'[^\n]', ' ', text[start:pos])
    code = ''.join(out)
    for match in re.finditer(r'@\[', code):
        pos, depth = match.end(), 1
        while pos < len(code) and depth:
            depth += (code[pos] == '[') - (code[pos] == ']')
            pos += 1
        if depth:
            raise ValueError('unterminated attribute')
        out[match.start():pos] = re.sub(r'[^\n]', ' ', code[match.start():pos])
    return ''.join(out), comments


def module_imports(code):
    return [(name[0], line.end()) for line in IMPORT.finditer(code) for name in IDENT.finditer(line[1])]


def parse(code, comments):
    namespace, stack, declarations, errors = (), [], {}, []
    docs = [end for _, end, tag, body in comments if tag == '/--' and body[3:-2].strip()]
    for m in COMMAND.finditer(code):
        kind, start = m['kind'], m.start('kind')
        arg = ARG.match(code, m.end())
        if kind in {'namespace', 'section'}:
            stack.append(namespace)
            if kind == 'namespace' and arg:
                namespace = qualified(namespace, arg[1])
        elif kind == 'end':
            if stack:
                namespace = stack.pop()
        elif kind == 'set_option':
            opt = OPTION.match(code, m.end())
            if opt and (opt[1].split('.')[-1] in {'maxHeartbeats', 'maxRecDepth', 'maxMemory', 'maxSteps'}
                        or opt[1].startswith('linter.')):
                if not opt[3] or re.match(r'\s*(?:section|namespace)\b', code[opt.end():]):
                    errors.append((start, 'unscoped option ' + opt[1]))
        elif arg and 'private' not in m['mods'].split():
            # Only command-local wrappers can intervene between documentation and its declaration.
            prior = next((end for end in reversed(docs) if end <= m.start('mods')), None)
            gap = code[prior:m.start('mods')] if prior is not None else 'undocumented'
            gap = re.sub(r'\b(?:set_option|omit|include)\b[^\n]*?\bin\b', '', gap)
            declarations[qualified(namespace, arg[1])] = (kind, start, not gap.strip())
    return declarations, errors


def authored(root):
    for package in ('proofs', 'proofs-runtime'):
        base = root / package
        if not base.is_dir():
            raise ValueError('missing package ' + str(base))
        for folder, dirs, names in os.walk(base):
            dirs[:] = sorted(d for d in dirs if d not in EXCLUDED)
            for name in sorted(names):
                path = Path(folder) / name
                if name.endswith('.lean') and path.relative_to(root).as_posix() not in GENERATED:
                    yield path


def source_roots(root):
    """Locate the sibling verifier, vendor trees and installed Lake packages."""
    roots = [root / p for p in ('proofs', 'proofs-runtime', 'slh/proofs')]
    for package in ('proofs', 'proofs-runtime', 'slh/proofs'):
        for subdir in ('vendor', '.lake/packages'):
            base = root / package / subdir
            if base.is_dir():
                for dependency in sorted(base.iterdir()):
                    if dependency.is_dir():
                        roots.extend((dependency, dependency / 'src'))
    return roots


def resolve_external(root, imported, declarations, wanted, seen):
    """Follow actual imports, adding exact source-declared names until roots resolve."""
    roots = source_roots(root)
    queue = deque(imported)
    visited = set()
    leaves = re.compile('|'.join(re.escape(n[-1]) for n in wanted - declarations) or r'(?!)')
    while queue and not wanted <= declarations:
        module = queue.popleft()
        if module in visited:
            continue
        visited.add(module)
        parts = name_parts(module)
        relative = Path(*parts[:-1], parts[-1] + '.lean')
        path = next((base / relative for base in roots if (base / relative).is_file()), None)
        if path is None or path.resolve() in seen:
            continue
        seen.add(path.resolve())
        text = path.read_text()
        code, comments = mask(text)
        if leaves.search(code):
            found, _ = parse(code, comments)
            declarations.update(found)
        queue.extend(name for name, _ in module_imports(code))


def lint(root):
    errors, known, deps, references = [], set(), set(), []

    def report(path, text, offset, message):
        errors.append(f'{path.relative_to(root)}:{text.count(chr(10), 0, offset) + 1}: {message}')

    for package in ('proofs', 'proofs-runtime'):
        path = root / package / 'THEOREMS.md'
        text = path.read_text()
        for match in re.finditer(r'`([^`]+)`', text):
            spelling = match[1]
            if not IDENT.fullmatch(spelling) or len(name_parts(spelling)) < 2:
                report(path, text, match.start(), 'expected fully qualified Lean declaration name: ' + spelling)
            else:
                references.append((qualified((), spelling), path, text, match.start(), spelling))
    wanted = {name for name, *_ in references}
    paths = list(authored(root))
    if not paths:
        raise ValueError('no authored Lean sources')
    for path in paths:
        text = path.read_text()
        code, comments = mask(text)
        found, issues = parse(code, comments)
        known.update(found)
        imported = module_imports(code)
        deps.update(name for name, _ in imported)
        header = comments[0][3] if comments and comments[0][0] == 0 and text.startswith('/-\n') else ''
        if not re.search(r'(?m)^Copyright \(c\) \d{4}(?:-\d{4})? QuantuLabs\. All rights reserved\.$', header):
            issues.append((0, 'missing project copyright notice'))
        if 'Released under Apache 2.0 license as described in the file LICENSE.\n' not in header:
            issues.append((0, 'missing Apache 2.0 licence notice'))
        after = max((end for _, end in imported), default=0)
        doc = next((c for c in comments if c[2] == '/-!'), None)
        preamble = code[after:doc[0]].strip() if doc else ''
        if not doc or doc[0] < after or not re.fullmatch(r'(?:module\s*)?(?:prelude)?', preamble):
            issues.append((after, 'missing module doc immediately after imports'))
        elif not re.match(r'/-!\s*#[ \t]+[^\s-]', doc[3]):
            issues.append((doc[0], 'module doc needs a # title'))
        for name, (kind, pos, documented) in found.items():
            if not documented and (kind in DEFINITIONS or (kind in THEOREMS and name in wanted)):
                issues.append((pos, 'missing docstring for ' + '.'.join(name)))
        for pos, message in issues:
            report(path, text, pos, message)
    resolve_external(root, sorted(deps), known, wanted, set(p.resolve() for p in paths))
    for name, path, text, pos, spelling in references:
        if name not in known:
            report(path, text, pos, 'unknown public Lean declaration ' + spelling)
    return paths, errors


def main():
    if len(sys.argv) > 2:
        raise ValueError('usage: lint.py [REPOSITORY_ROOT]')
    root = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parents[2]
    paths, errors = lint(root)
    if errors:
        print('\n'.join(errors))
    print(f'lint: {len(paths)} authored files, {len(errors)} errors')
    return bool(errors)


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit('lint: ' + str(exc))
