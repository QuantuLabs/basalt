"""Link the production entry to the translated wallet core and receipt verifier."""
from hashlib import sha256
from pathlib import Path
import re
import sys
import textwrap

work = Path(sys.argv[1])
root = Path(__file__).resolve().parents[2]
slh = root / "slh/proofs/BasaltSlh"
libraries = {
    "basalt_core": (work / "BasaltCore.lean").read_text(),
    "basalt_slh": (slh / "Types.lean").read_text() + (slh / "Funs.lean").read_text(),
}
entry = work / "BasaltEntry"
template = (entry / "FunsExternal_Template.lean").read_text()
externals = re.findall(r"^(?:axiom|opaque)\s+(\S+)", template, re.M)
library_calls = {"core.result.Result.ok", "Slice.Insts.CoreCmpPartialEqArray.eq"}
if {name for name in externals if not name.startswith("basalt_core.")} != library_calls:
    sys.exit(f"unexpected entry imports: {externals}")

source_id = sha256((root / "program/src/entry.rs").read_bytes()).hexdigest()[:12]
header = f"""/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import BasaltCore
public import Basalt.EntryStd
public import BasaltSlh.Funs

/-! # Production instruction dispatch

Translation of `program/src/entry.rs` at source {source_id}.
The runtime supplies account and invocation operations.
The loader prelude is in `program/src/adapter.rs`.
-/
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace basalt
set_option autoImplicit false
"""


def definitions(name):
    raw = (entry / name).read_text()
    _, body = raw.split("\nnamespace basalt\n")
    body, end = body.rsplit("\nend basalt\n", 1)
    if end.strip():
        sys.exit(f"unexpected trailing declarations in {name}")
    for block in body.strip().split("\n\n"):
        shared = re.search(r"\b((?:structure|inductive|def) (basalt_core|basalt_slh)\."
                           r"([\w.]+)\b.*)", block, re.S)
        if shared:
            library = shared[2]
            declaration = shared[1].replace(library + ".", "").strip()
            if declaration + "\n\n" not in libraries[library]:
                sys.exit(f"entry and {library} disagree on {shared[3]}")
            continue
        closure_type = re.search(r"^def entry\.(?:array|rent_floor)\.closure(?:_1)? \(", block, re.M)
        if "::call_once]:" in block.partition("-/")[0] or closure_type:
            block = "set_option linter.unusedVariables false in\n" + block
        # Registry paths in Charon source locations depend on the Cargo home.
        yield re.sub(r"(Source: ')[^'\n]*/(solana-program-error-[^/]+/src/)", r"\1\2", block)


types = "\n\n".join(definitions("Types.lean"))
functions = "\n\n".join(definitions("Funs.lean"))
# Keep deep match branches legible without changing the translated terms.
namespaces = ("core.result.Result.Insts.CoreOpsTry_traitFromResidualResult",
              "core.slice.index", "solana_program_error.ProgramError")
opens = "\n".join("open " + ns for ns in namespaces)
body = "\n\n".join((types, opens, functions))
lines = []
for line in body.splitlines():
    if len(line) > 100:
        if line.startswith("/--"):
            line = textwrap.fill(line, width=100, subsequent_indent="    ")
        else:
            for ns in namespaces:
                line = line.replace(ns + ".", "")
    lines.append(line)
body = "\n".join(lines)
(work / "Entry.lean").write_text(header + "\n" + body + "\n\nend basalt\n")
