#!/usr/bin/env python3
"""Correct the two checked, finite-score OneRE 0LB leaf bounds.

The generated Cut.bounded leaves must use the exact bound of the supplied
source theorem, not the zero reserved for nonhalting certificates.
No proposition is weakened beyond the already declared child score.
"""
from pathlib import Path
import re, sys

NAMES = ("Agent32Raw30OneREZeroLBR0", "Agent32Raw30OneREZeroLBDouble")
PATTERN = re.compile(
    r"((?:BB6\.)?(?:" + "|".join(NAMES) +
    r")\.table\s+)0(\s+(?:BB6\.)?(?:" + "|".join(NAMES) + r")\.safe\b)"
)
EXPECTED = {"Raw30OneREZeroLBTree083", "Raw30OneREZeroLBTree893"}

def correct(src):
    return PATTERN.subn(r"\g<1>24000000\g<2>", src)

def main():
    proof = Path(sys.argv[1])
    changes = {}
    for p in sorted(proof.glob("*.lean")):
        old = p.read_text()
        new, count = correct(old)
        if count:
            changes[p.stem] = (p, new, count)
    assert set(changes) == EXPECTED, sorted(changes)
    assert sum(x[2] for x in changes.values()) == 2, changes.keys()
    for p,new,_ in changes.values():
        p.write_text(new)
    print("Corrected exactly two finite-score Cut.bounded leaves", flush=True)

if __name__ == "__main__":
    main()
