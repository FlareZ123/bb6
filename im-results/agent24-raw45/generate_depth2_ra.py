#!/usr/bin/env python3
"""Raw45 B1=0RA/A1=1LB: full literal parent with 16 sweep grafts.

Discovery is untrusted; the emitted root uses the existing original-source
ZipThreeHoleAudit and Raw45ZipHybrid kernel checks. The 16 grafts include
E/F conjugates and the literal 24-way audit checks them independently.
"""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as extended
import sweep_synth as synth

PARENTS = {
    "ra1lb": "1RB1LB_1RC0RA_0RD---_1LD1RB_------_------",
}
MACHINES = [
    "1RB1LB_1RC0RA_0RD0RE_1LD1RB_0RC0RF_---0RC",
    "1RB1LB_1RC0RA_0RD0RE_1LD1RB_0RC0RF_---0RE",
    "1RB1LB_1RC0RA_0RD0RE_1LD1RB_0RC0RF_---1LE",
    "1RB1LB_1RC0RA_0RD0RE_1LD1RB_0RC1RF_---0LC",
    "1RB1LB_1RC0RA_0RD0RE_1LD1RB_1LE0RF_---0RC",
    "1RB1LB_1RC0RA_0RD0RE_1LD1RB_1LF0RC_1LE---",
    "1RB1LB_1RC0RA_0RD0RF_1LD1RB_---0RC_0RC0RE",
    "1RB1LB_1RC0RA_0RD0RF_1LD1RB_---0RF_0RC0RE",
    "1RB1LB_1RC0RA_0RD0RF_1LD1RB_---1LF_0RC0RE",
    "1RB1LB_1RC0RA_0RD0RF_1LD1RB_---0LC_0RC1RE",
    "1RB1LB_1RC0RA_0RD0RF_1LD1RB_1LF---_1LE0RC",
    "1RB1LB_1RC0RA_0RD0RF_1LD1RB_---0RC_1LF0RE",
    "1RB1LB_1RC0RA_0RD1LE_1LD1RB_0RE0RF_---0RC",
    "1RB1LB_1RC0RA_0RD1LE_1LD1RB_0RD0RF_---0RE",
    "1RB1LB_1RC0RA_0RD1LF_1LD1RB_---0RC_0RF0RE",
    "1RB1LB_1RC0RA_0RD1LF_1LD1RB_---0RF_0RD0RE",
]

def short_packets(p, result):
    entry, family, steps, a, b = result
    out = []
    for s in steps:
        if not isinstance(s, synth.Finite):
            out.append(s)
            continue
        c = s.start
        remaining = s.k
        while remaining:
            k = min(remaining, 5)
            end = c
            for _ in range(k):
                end = synth.step(p, end)
            out.append(synth.Finite(c, end, k))
            c = end
            remaining -= k
        assert c == s.end
    return entry, family, out, a, b

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("key", choices=PARENTS)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for i, machine in enumerate(MACHINES):
        p = base.parse(machine)
        result = synth.discover(p, 4000, 250) or synth.discover(p, 4000, 250, multi=True)
        if result is None:
            raise RuntimeError("unresolved recurrence: " + machine)
        mod = f"Raw45D2Auto{args.key.upper()}Growth{i:02d}"
        (args.out / (mod + ".lean")).write_text(
            synth.emit(p, mod, short_packets(p, result)), encoding="utf-8")
        extended.EXTERNAL[machine] = mod
        print(f"{mod}: {machine}; entry={result[0]}, cost={result[3]}n+{result[4]}", flush=True)
    base.PARENTS = PARENTS
    base.BOUND = extended.BOUND
    base.audit = extended.audit
    base.emit_tree = extended.emit_tree
    base.emit_child = extended.emit_child
    base.emit_parent(args.out, args.key)

if __name__ == "__main__":
    main()
