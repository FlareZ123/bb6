#!/usr/bin/env python3
"""Untrusted FAR synthesis for the 24-control / 16-symbol F344 block TM.

The block transducer is derived by derive.py.  A candidate is only a search
result: it becomes a theorem only after a separate generic Lean checker and
the exact block-to-bit simulation bridge accept it.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from z3 import And, BitVec, BitVecVal, Bool, Extract, Implies, Or, SolverFor, ULT, is_true, sat, unsat

from derive import STATE_NAMES, transduce

Q = 24
A = 16
BLANK = 0
START = 1 * 4  # B, offset 0


def reverse4(x: int) -> int:
    return sum(((x >> i) & 1) << (3 - i) for i in range(4))


def make_table(reflected: bool):
    base = []
    for q in range(6):
        for offset in range(4):
            row = []
            for block in range(16):
                t = transduce(q, offset, block)
                if t["kind"] == "loop":
                    raise AssertionError(f"block loop at {STATE_NAMES[q]}{offset}/{block:X}")
                if t["kind"] == "halt":
                    row.append(None)
                else:
                    row.append((
                        int(t["new_block"], 16),
                        t["exit_side"] == "R",
                        STATE_NAMES.index(t["new_state"]) * 4 + int(t["new_offset"]),
                        int(t["steps"]),
                    ))
            base.append(row)

    if not reflected:
        return base, START

    # Reflection reverses block order, the four bits within each block, and
    # physical direction.  Offset o is sent to 3-o.
    out = [[None for _ in range(A)] for _ in range(Q)]
    for q in range(6):
        for offset in range(4):
            for block in range(A):
                original = base[q * 4 + (3 - offset)][reverse4(block)]
                if original is None:
                    out[q * 4 + offset][block] = None
                else:
                    write, right, next_control, cost = original
                    next_q, next_offset = divmod(next_control, 4)
                    out[q * 4 + offset][block] = (
                        reverse4(write), not right,
                        next_q * 4 + (3 - next_offset), cost,
                    )
    return out, 1 * 4 + 3  # reflected B, offset 3


def solve_one(table, start_control: int, d: int, timeout_ms: int, reflected: bool):
    """Find a finite-automata certificate for this Q-state, A-symbol TM."""
    n = Q * d + 1
    halt = n - 1
    width = max(1, d.bit_length())
    solver = SolverFor("QF_BV")
    solver.set(timeout=timeout_ms)

    delta = [
        [BitVec(f"delta_{d}_{int(reflected)}_{l}_{a}", width) for a in range(A)]
        for l in range(d)
    ]
    for l in range(d):
        for a in range(A):
            solver.add(ULT(delta[l][a], BitVecVal(d, width)))
    solver.add(delta[0][BLANK] == BitVecVal(0, width))

    # Canonicalize DFA state names: every nonzero state has a predecessor
    # with a smaller index.  This removes unreachable-state permutations.
    for state in range(1, d):
        predecessors = [
            delta[j][a] == BitVecVal(state, width)
            for j in range(state) for a in range(A)
        ]
        solver.add(Or(*predecessors))

    edges = [
        [BitVec(f"edge_{d}_{int(reflected)}_{a}_{s}", n) for s in range(n)]
        for a in range(A)
    ]
    zero = [Bool(f"zero_{d}_{int(reflected)}_{s}") for s in range(n)]

    def has_edge(mask, target: int):
        return Extract(target, target, mask) == BitVecVal(1, 1)

    halt_mask = BitVecVal(1 << halt, n)
    for a in range(A):
        solver.add(edges[a][halt] == halt_mask)
    solver.add(zero[halt])

    # Exact fixed point for the all-blank block suffix.
    for s in range(n):
        successors = [
            And(has_edge(edges[BLANK][s], t), zero[t])
            for t in range(n)
        ]
        solver.add(zero[s] == Or(*successors))
    solver.add(zero[start_control] == False)

    compose_cache = {}

    def composed_mask(write: int, old_symbol: int, next_control: int, j: int):
        key = (write, old_symbol, next_control, j)
        if key not in compose_cache:
            intermediate = Q * j + next_control
            source_mask = edges[old_symbol][intermediate]
            out = BitVecVal(0, n)
            for v in range(n):
                out = out | If(
                    has_edge(source_mask, v),
                    edges[write][v],
                    BitVecVal(0, n),
                )
            compose_cache[key] = out
        return compose_cache[key]

    for left_state in range(d):
        for control in range(Q):
            src = Q * left_state + control
            for symbol in range(A):
                transition = table[control][symbol]
                if transition is None:
                    solver.add(has_edge(edges[symbol][src], halt))
                    continue

                write, right, next_control, _cost = transition
                if right:
                    for dst_left_state in range(d):
                        solver.add(Implies(
                            delta[left_state][write] == BitVecVal(dst_left_state, width),
                            has_edge(edges[symbol][src], Q * dst_left_state + next_control),
                        ))
                else:
                    for j in range(d):
                        for old_symbol in range(A):
                            dfa_match = (
                                delta[j][old_symbol] == BitVecVal(left_state, width)
                            )
                            comp = composed_mask(write, old_symbol, next_control, j)
                            solver.add(Implies(
                                dfa_match,
                                (comp & edges[symbol][src]) == comp,
                            ))

    result = solver.check()
    if result != sat:
        return result, None, solver.reason_unknown()

    model = solver.model()
    dfa = [
        model.eval(delta[l][a], model_completion=True).as_long()
        for l in range(d) for a in range(A)
    ]
    masks = [
        [
            model.eval(edges[a][s], model_completion=True).as_long()
            for s in range(n)
        ]
        for a in range(A)
    ]
    zmask = sum(
        1 << s for s in range(n)
        if is_true(model.eval(zero[s], model_completion=True))
    )
    return result, {
        "alphabet_size": A,
        "control_states": Q,
        "dfa_states": d,
        "reflected": reflected,
        "start_control": start_control,
        "dfa": dfa,
        "masks": masks,
        "zmask": zmask,
    }, ""


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--min-dfa", type=int, default=1)
    parser.add_argument("--max-dfa", type=int, default=3)
    parser.add_argument("--timeout-ms", type=int, default=60000)
    parser.add_argument("--candidate-out", type=Path, default=Path("block-far-candidate.json"))
    parser.add_argument("--no-reflect", action="store_true")
    args = parser.parse_args()

    if not 1 <= args.min_dfa <= args.max_dfa <= 6:
        parser.error("require 1 <= --min-dfa <= --max-dfa <= 6")
    if args.timeout_ms <= 0:
        parser.error("--timeout-ms must be positive")

    orientations = [False] if args.no_reflect else [False, True]
    outcomes = []
    for reflected in orientations:
        table, start_control = make_table(reflected)
        halts = sum(t is None for row in table for t in row)
        exits = Q * A - halts
        max_cost = max(t[3] for row in table for t in row if t is not None)
        assert halts == 53 and exits == 331 and max_cost == 13
        print(
            f"F344 block TM: Q={Q} A={A} start={start_control} "
            f"halts={halts} exits={exits} max_cost={max_cost} "
            f"reflected={int(reflected)}",
            file=sys.stderr, flush=True,
        )
        for d in range(args.min_dfa, args.max_dfa + 1):
            result, cert, reason = solve_one(
                table, start_control, d, args.timeout_ms, reflected
            )
            status = str(result).upper()
            record = {
                "dfa_states": d,
                "reflected": reflected,
                "status": status,
                "reason": reason,
            }
            outcomes.append(record)
            print(
                f"{status} dfa={d} reflected={int(reflected)}"
                + (f" reason={reason}" if reason else ""),
                file=sys.stderr, flush=True,
            )
            if cert is not None:
                cert["machine"] = "F344-four-cell-block-transducer"
                cert["outcomes_before_hit"] = outcomes
                cert["block_halts"] = halts
                cert["block_exits"] = exits
                cert["max_block_cost"] = max_cost
                args.candidate_out.write_text(json.dumps(cert, indent=2) + "\n")
                print(f"HIT {args.candidate_out}", flush=True)
                return 0

    args.candidate_out.write_text(json.dumps({
        "machine": "F344-four-cell-block-transducer",
        "block_halts": 53,
        "block_exits": 331,
        "max_block_cost": 13,
        "outcomes": outcomes,
        "conclusion": "no certificate found within this bounded DFA search",
    }, indent=2) + "\n")
    print("NO_CERTIFICATE_WITHIN_SEARCH_BOUND", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
