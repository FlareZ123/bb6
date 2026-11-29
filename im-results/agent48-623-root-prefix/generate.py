#!/usr/bin/env python3
"""Generate a blockwise kernel certificate; the generator is not trusted.

Each block's success is recomputed by Lean's kernel, and the final theorem
composes source refinement, root monotonicity and the accepted halting gate.
"""
import argparse
from pathlib import Path
import sys

# Large endpoint literals are deliberate; there is no untrusted parsing path
# into the theorem. Lean must check every generated block.
sys.set_int_max_str_digits(0)


def eval_a(a, k, m):
    while True:
        if k % 3 == 2:
            return a + 1, k // 3, m
        if a == 0:
            return None if k % 3 == 0 else (0, k // 3, m)
        if k % 3 == 0:
            return a - 1, k // 3, m + 2
        k //= 3
        m += 2*k + 3
        a -= 1


def drain(a, b, d):
    while b:
        p = eval_a(a, b-1, d+2*b+3)
        if p is None or p[1] >= b:
            return None
        a, b, d = p
    return a, d


def step(a, d):
    if a == 0:
        return drain(d+1, 2, 2) if d % 2 else (d, 7)
    if d % 2 and a >= d+5:
        return drain(a-d-5, d+3, 5)
    if not d % 2 and a >= d+3:
        return drain(a-d-2, d+2, 2)
    if a % 2:
        return None
    if a == d+2:
        return drain(0, a, 2)
    if d % 2:
        return drain(d+4-a, a-1, 3)
    p = eval_a(d+1-a, a, 2*a+5)
    return drain(*p) if p else None


def generate(n, block, fuel):
    states = [(0, 7)]
    cutoff = 14*3**n + 35*n + 89
    while sum(states[-1]) <= cutoff:
        a, d = states[-1]
        m, L = sorted((a, d))
        k = (m+3).bit_length()
        if m >= 19680 and (abs(L-13*m) <= 35*k+89 or abs(4*L-7*m) <= 23*k+51):
            raise ValueError(f"conservative guard failed at root visit {len(states)-1}")
        z = step(a, d)
        if z is None:
            raise ValueError(f"recurrence failed at root visit {len(states)-1}")
        states.append(z)
    t = len(states)-1
    out = [
        "import Agent48RootPrefix",
        f"namespace BB6.Agent48Prefix{n}",
        "open BB6.Agent48RootPrefix",
        "open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA",
        "open BB6.Agent49ParitySource BB6.Agent27ThreeStepStripSource",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        "theorem prefix_0 : certifiedPrefix 0 (.D 0 7) := prefix_zero",
    ]
    i = 0
    while i < t:
        j = min(i+block, t)
        x, y = states[j]
        out.extend([
            f"theorem prefix_{j} : certifiedPrefix {j} (.D {x} {y}) := by",
            f"  exact prefix_advance (F := {fuel}) (k := {j-i}) prefix_{i} (by decide +kernel)",
            "",
        ])
        i = j
    x, y = states[t]
    out.extend([
        f"theorem cutoff_mass : 14*3^{n} + 35*{n}+89 < {x}+{y} := by decide +kernel",
        "",
        f"theorem target_halt_implies_n{n+1}_thin_strip (hh : BusyBeaver.IsHalt target) :",
        f"    ∃ t u v k, run t = some (.D u v) ∧ {n+1} ≤ k ∧",
        "      3^(k-1)-3 ≤ min u v ∧ min u v+3 < 3^k ∧ thinStrip u v k := by",
        f"  exact target_halt_implies_deeper prefix_{t} cutoff_mass hh",
        "",
        f"#print axioms target_halt_implies_n{n+1}_thin_strip",
        f"#print axioms prefix_{t}",
        "#print axioms cutoff_mass",
        f"end BB6.Agent48Prefix{n}",
    ])
    return "\n".join(out)+"\n", t


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--depth", type=int, default=512)
    p.add_argument("--block", type=int, default=32)
    p.add_argument("--fuel", type=int)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    if args.depth < 10 or args.block < 1 or (args.fuel is not None and args.fuel < 1):
        p.error("depth >= 10, block >= 1, and positive fuel required")
    fuel = args.fuel if args.fuel is not None else max(1024, 2*args.depth+64)
    s, t = generate(args.depth, args.block, fuel)
    args.output.write_text(s, encoding="utf-8")
    print(f"depth={args.depth} cutoff_steps={t} bytes={len(s.encode())} fuel={fuel}")
