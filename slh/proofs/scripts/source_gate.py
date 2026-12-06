"""Shared conservative source policy and owned-module classification."""
import re

FORBIDDEN = set(('sorry admit axiom unsafe partial opaque native_decide bv_decide stop exit '
                 'implemented_by extern skipKernelTC ofReduceBool ofReduceNat sorryAx').split())
VERIFIER_FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|bv_decide|ofReduceBool|ofReduceNat|"
    r"unsafe|implemented_by|extern|skipKernelTC)\b|\+\s*native\b|warningAsError\s+false\b"
)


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


def source_violations(raw, *, verifier=False):
    src = code(raw)
    words = set(re.findall(r'[\w]+', src))
    bad = set()
    if verifier:
        # The verifier uses stop/exit as local names; commands still terminate checking.
        words -= {'stop', 'exit'}
        if re.search(r'(?:#\s*|^\s*)(?:stop|exit)\b', src, re.MULTILINE):
            bad.add('early termination')
        bad.update(m.group() for m in VERIFIER_FORBIDDEN.finditer(raw))
    bad.update(words & FORBIDDEN)
    if re.search(r'\+\s*native\b|native\s*:=\s*true', src):
        bad.add('native evaluation')
    if re.search(r'warningAsError\s+false\b', src):
        bad.add('warnings disabled')
    return bad


def is_module(text):
    return code(text).lstrip().split(None, 1)[:1] == ['module']


def import_only_facade(name, text, *, verifier=False):
    if not verifier or name != 'BasaltSlh':
        return False
    lines = [line.strip() for line in code(text).splitlines() if line.strip()]
    if lines[:1] == ['module']:
        lines = lines[1:]
    return bool(lines) and all(re.fullmatch(
        r'(?:public )?import (?:all )?[A-Za-z_][A-Za-z0-9_.]*', line
    ) for line in lines)
