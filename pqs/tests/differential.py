#!/usr/bin/env python3
"""Compare original and candidate host verifiers on structured mutations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random

from host_test import load_verify, read_cases, verify_case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("corpus", nargs="+", type=Path)
    parser.add_argument("--runs", type=int, default=200_000)
    parser.add_argument("--seed", type=int, default=205)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    verify = [load_verify(path) for path in (args.original, args.candidate)]
    positives = [(label, inputs) for path in args.corpus
                 for label, valid, *inputs in read_cases(path) if valid]
    with_message = [(label, inputs) for label, inputs in positives if inputs[2]]
    with_context = [(label, inputs) for label, inputs in positives if inputs[1]]

    def compare(inputs, expected, label):
        a, b = [verify_case(fn, *inputs) for fn in verify]
        if a[0] != expected or b[0] != a[0] or bytes(a[1]) != bytes(b[1]):
            raise AssertionError(f"{label}: expected={expected} original={a[0]} candidate={b[0]}")

    for label, inputs in positives:
        compare(inputs, 1, label)

    # Each region gets both mutation widths, including each individual path node and chain.
    regions = [("pk", 0, 0), ("message", 2, 0), ("R", 3, 0)]
    if with_context:
        regions.append(("context", 1, 0))
    for tree in range(14):
        for node in range(13):
            name = "FORS path" if node else "FORS secret"
            regions.append((name, 3, 16 + (tree * 13 + node) * 16))
    for layer in range(7):
        for node in range(44):
            name = "WOTS chain" if node < 35 else "XMSS path"
            regions.append((name, 3, 2928 + (layer * 44 + node) * 16))
    if not with_message or args.runs < 2 * len(regions):
        parser.error("need message-bearing positives and enough runs to cover both widths per region")

    counts = Counter()
    for i in range(args.runs):
        width = "multi" if (i // len(regions)) % 2 else "single"
        name, field, start = regions[i % len(regions)]
        sources = positives
        if name == "message":
            sources = [(label, inputs) for label, inputs in with_message if len(inputs[2]) >= 2]
        if name == "context":
            sources = [(label, inputs) for label, inputs in with_context if len(inputs[1]) >= 2]
        label, original = rng.choice(sources)
        mutated = bytearray(original[field])
        end = start + 16 if field == 3 else len(mutated)
        size = 1 if width == "single" else rng.randint(2, min(8, end - start))
        for offset in rng.sample(range(start, end), size):
            mutated[offset] ^= rng.randint(1, 255)
        inputs = list(original)
        inputs[field] = bytes(mutated)
        compare(inputs, 0, f"seed {args.seed} iteration {i} {label} {name} @{start}")
        counts[f"{name}/{width}"] += 1
        if (i + 1) % 20_000 == 0:
            print(json.dumps({"compared": i + 1}), flush=True)

    print(json.dumps({"seed": args.seed, "positives": len(positives), "mutations": args.runs,
                      "regions": len(regions), "counts": dict(counts), "mismatches": 0}), flush=True)


if __name__ == "__main__":
    main()
