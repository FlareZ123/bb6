#!/usr/bin/env python3
"""Discover and emit depth-two Raw45 covers without maintaining a hand-copied roster.

Search is untrusted: every synthesized growth proof, every literal-table graft
and every finite certificate must pass the ordinary Lean source gate.
"""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as extended
import sweep_synth as synth

PARENTS = {
    key: f"1RB---_1RC1LC_0RD{move}_1LD1RB_------_------"
    for key, move in zip(("da", "db", "dc", "dd", "de", "dg", "df", "dh"),
                         ("0LA", "0LE", "0RA", "0RE", "1LA", "1RA", "1LE", "1RE"))
}
extended.EXTERNAL.update({
    "1RB---_1RC1LC_0RD1RE_1LD1RB_1RA1LF_1LC0LF": "Raw45DHOctal",
    "1RB---_1RC1LC_0RD1LE_1LD1RB_1RD0LF_0LA0LC": "Raw45DFStack",
    "1RB1RA_1RC1LC_0RD1LE_1LD1RB_0RF0LE_1RA---": "Raw45DFTernaryShift",
    "1RB1RA_1RC1LC_0RD1LE_1LD1RB_---1LF_0RA0LE": "Raw45DFBQ:true:neverQ",
    "1RB1RA_1RC1LC_0RD1LE_1LD1RB_---1LF_0RA0LF": "Raw45DFBQ:false:neverB",
    "1RB1RF_1RC1LC_0RD1LE_1LD1RB_0RA0LE_---1RA": "Raw45DFCounter",
    "1RB0LF_1RC1LC_0RD1RE_1LD1RB_---1RA_0RA1LF": "Raw45D2L1CRECounterABCD:0:neverA",
    "1RB0LF_1RC1LC_0RD1RE_1LD1RB_---1RA_0RB1LF": "Raw45D2L1CRECounterABCD:1:neverB",
    "1RB0LF_1RC1LC_0RD1RE_1LD1RB_---1RA_0RC1LF": "Raw45D2L1CRECounterABCD:2:neverC",
    "1RB0LF_1RC1LC_0RD1RE_1LD1RB_---1RA_0RD1LF": "Raw45D2L1CRECounterABCD:3:neverD",
    "1RB0LF_1RC1LC_0RD1RE_1LD1RB_---1RA_0RE1LF": "Raw45D2L1CRECounterE",
    "1RB0RA_1RC1LC_0RD0LE_1LD1RB_1RA1LF_1LE---": "Raw45D2L1CLECounter",
})

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("key", choices=list(PARENTS))
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    key, out = args.key, args.out
    out.mkdir(parents=True, exist_ok=True)
    count = 0

    def audit(p, stats):
        nonlocal count
        machine = base.fmt(p)
        ext = extended.EXTERNAL.get(machine)
        if ext is not None:
            stats["external"] += 1
            return ("external", ext)
        result = extended.scan_fast(p, 100)
        if result[0] == "open":
            for k in range(1, 9):
                cert = base.ngram(p, k)
                if cert is not None:
                    stats["ngram"] += 1
                    return ("ngram", p, cert)
            result = extended.scan_fast(p, 1000, 64)
        if result[0] == "open":
            proof = synth.discover(p, 4000, 250) or synth.discover(p, 4000, 250, multi=True)
            if proof:
                mod = f"Raw45D2Auto{key.upper()}Growth{count:02d}"
                count += 1
                (out / (mod + ".lean")).write_text(synth.emit(p, mod, proof), encoding="utf-8")
                extended.EXTERNAL[machine] = mod
                stats["external"] += 1
                return ("external", mod)
            result = extended.scan_fast(p, extended.BOUND - 6, 64)
        if result[0] == "cycle":
            stats["cycle"] += 1
            return result
        if result[0] != "query":
            raise RuntimeError(f"undecided residual: {machine}")
        _, n, slot = result
        stats["max_query"] = max(stats["max_query"], n)
        if n + 6 > extended.BOUND:
            raise RuntimeError(f"query exceeds weighted bound: {n}")
        if p.count(-1) == 1:
            stats["last"] += 1
            return ("last", n, slot)
        stats["split"] += 1
        return ("split", n, slot, [audit(base.refine(p, slot, m), stats) for m in range(24)])

    base.PARENTS = PARENTS
    base.BOUND = extended.BOUND
    base.audit = audit
    base.emit_tree = extended.emit_tree
    base.emit_child = extended.emit_child
    base.emit_parent(out, key)

if __name__ == "__main__":
    main()
