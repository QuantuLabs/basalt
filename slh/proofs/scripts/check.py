#!/usr/bin/env python3
"""Reproduce the extraction, build every owned Lean module and audit its declarations."""
import fcntl
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
from source_gate import import_only_facade, is_module, source_violations


def guarded(args):
    """Keep simultaneous Lean subprocesses of this command inside the group RSS limit."""
    print("+", *args, flush=True)
    with subprocess.Popen(args, start_new_session=True) as process:
        try:
            while process.poll() is None:
                try:
                    process.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    rows = subprocess.check_output(["ps", "-axo", "pgid=,rss="], text=True)
                    rss = sum(int(size) for pgid, size in (row.split() for row in rows.splitlines())
                              if int(pgid) == process.pid)
                    if rss > 10_000_000:
                        raise SystemExit(f"Lean process group exceeded the memory limit ({rss} KiB)")
            if process.returncode:
                raise SystemExit(process.returncode)
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)


def main():
    if len(sys.argv) > 2:
        sys.exit("usage: scripts/check.py [scratch-directory]")
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ["LAKE_NO_CACHE"] = "1"
    scratch = Path(sys.argv[1] if len(sys.argv) == 2 else ".lake/check").resolve()
    if scratch.is_relative_to(ROOT) and not scratch.is_relative_to(Path(".lake").resolve()):
        sys.exit("use a scratch directory outside the sources or under .lake")
    Path(".lake").mkdir(exist_ok=True)
    scratch.mkdir(parents=True, exist_ok=True)
    sources = {}
    facades = set()
    for folder, dirs, names in os.walk("."):
        dirs[:] = [d for d in dirs if d not in {".lake", "vendor", ".git", "target"}]
        for name in sorted(names):
            path = Path(folder) / name
            template = path == Path("scripts/Audit.lean.in")
            if path.suffix != ".lean" and not template:
                continue
            source = path.read_text()
            bad = source_violations(source, verifier=True)
            if bad:
                sys.exit(f"{path}: {', '.join(sorted(bad))}")
            if not template:
                mod = ".".join(path.with_suffix("").parts)
                sources[mod] = is_module(source)
                if import_only_facade(mod, source, verifier=True):
                    facades.add(mod)
                    print(f"IMPORTS ONLY {mod}: no declarations", flush=True)
    if not sources:
        sys.exit("no Lean sources")
    print(f"Source scan passed for {len(sources)} modules.", flush=True)
    with Path(".lake/slh-check.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        subprocess.run(["bash", "scripts/link-aeneas.sh", "--check"], check=True)
        with tempfile.TemporaryDirectory(dir=scratch) as fresh:
            subprocess.run(["bash", "scripts/extract.sh", "--check", fresh], check=True)
        modules = sorted(sources)
        targets = ["+" + m + ":olean" for m in modules]
        guarded(["lake", "--no-cache", "--wfail", "build", "slh_vectors", *targets])
        template = Path("scripts/Audit.lean.in").read_text()
        for modern in (False, True):
            group = [m for m in modules if sources[m] == modern and m not in facades]
            if not group:
                continue
            header = "module\npublic meta import Lean\n" if modern else "import Lean\n"
            imports = "".join(("import all " if modern else "import ") + m + "\n" for m in group)
            path = scratch / ("ModuleAudit.lean" if modern else "PlainAudit.lean")
            path.write_text(header + imports + template + '\naudit_owned "' + ' '.join(group) + '"\n')
            guarded(["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", "-M8192", "-j1", str(path)])


if __name__ == "__main__":
    main()
