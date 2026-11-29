#!/usr/bin/env python3
"""Rebuild the 19-bit two-sided FAR certificate for Box27's 12/19 first row.

The search is untrusted. The emitted Lean theorem is checked independently by
BB6.Agent4Automata.check against the original two-sided stack semantics.
"""
from __future__ import annotations

import argparse
import hashlib
from collections import defaultdict
from pathlib import Path

# Codes use 4*next + 2*write + right + 1; zero is the F1 hole.
CODES = (8, 20, 11, 22, 13, 13, 12, 19, 4, 17, 6, 0)
WIDTH = 19
MASK = (1 << WIDTH) - 1
LIMIT = 150_000


def push(x: int, bit: int) -> int:
    """19-bit shift register; bit is pushed at the near/head end."""
    return ((x << 1) | bit) & MASK


def close():
    tabs = [[0], [0]]
    ids = [{0: 0}, {0: 0}]
    dfa = [{}, {}]
    edges = [defaultdict(list), defaultdict(list)]
    edge_sets = [defaultdict(set), defaultdict(set)]
    wait = [defaultdict(list), defaultdict(list)]
    for d in range(2):
        edges[d][0].append((0, 0))
        edge_sets[d][0].add((0, 0))

    todo = [(0, 0, 0, 0)]
    seen = {todo[0]}
    failure = None
    capped = False

    def state(d: int, i: int, bit: int) -> int:
        key = (i, bit)
        if key in dfa[d]:
            return dfa[d][key]
        descriptor = push(tabs[d][i], bit)
        j = ids[d].get(descriptor)
        if j is None:
            j = len(tabs[d])
            tabs[d].append(descriptor)
            ids[d][descriptor] = j
        dfa[d][key] = j
        return j

    def add(config):
        nonlocal failure, capped
        if config in seen:
            return
        seen.add(config)
        todo.append(config)
        q, bit, _, _ = config
        if CODES[2 * q + bit] == 0:
            failure = config
        if len(todo) >= LIMIT:
            capped = True

    def pop(config, edge, pushed):
        q, _, left, right = config
        bit, predecessor = edge
        code = CODES[2 * q + config[1]]
        if code == 0:
            raise AssertionError(("undefined current transition", config))
        value = code - 1
        next_state = value >> 2
        moves_right = value & 1
        if moves_right:
            add((next_state, bit, pushed, predecessor))
        else:
            add((next_state, bit, predecessor, pushed))

    def add_edge(d: int, i: int, bit: int, predecessor: int):
        edge = (bit, predecessor)
        if edge in edge_sets[d][i]:
            return
        edge_sets[d][i].add(edge)
        edges[d][i].append(edge)
        for config, pushed in wait[d][i]:
            pop(config, edge, pushed)
            if failure is not None or capped:
                return

    cursor = 0
    while cursor < len(todo) and failure is None and not capped:
        config = todo[cursor]
        cursor += 1
        q, bit, left, right = config
        code = CODES[2 * q + bit]
        if code == 0:
            failure = config
            break
        value = code - 1
        write = (value >> 1) & 1
        moves_right = value & 1

        # A right move pushes onto the left stack; a left move pushes right.
        d = 0 if moves_right else 1
        pushed_stack = left if moves_right else right
        j = state(d, pushed_stack, write)
        add_edge(d, j, write, pushed_stack)

        # The opposite stack is popped; wake this state for every possible pop.
        other_stack = right if moves_right else left
        wait[1 - d][other_stack].append((config, j))
        for edge in edges[1 - d][other_stack]:
            pop(config, edge, j)
            if failure is not None or capped:
                break

    if failure is not None or capped:
        raise RuntimeError(("closure failed", failure, capped, len(todo)))
    if (len(tabs[0]), len(tabs[1]), len(todo)) != (119, 213, 2856):
        raise AssertionError(("unexpected certificate dimensions",
                              len(tabs[0]), len(tabs[1]), len(todo)))
    return tabs, dfa, edges, todo


def bit(value: int) -> str:
    return "true" if value else "false"


def trie(values: list[int]) -> str:
    if not values:
        return ".empty"
    if values == [0]:
        return ".leaf"
    even = [x // 2 for x in values if x % 2 == 0]
    odd = [x // 2 for x in values if x % 2 == 1]
    return f"(.branch {trie(even)} {trie(odd)})"


def emit(tabs, dfa, edges, todo) -> str:
    def stack(d: int) -> str:
        edge_rows = []
        for i in range(len(tabs[d])):
            row = sorted(edges[d][i])
            edge_rows.append("[" + ",".join(
                f"({bit(b)},{j})" for b, j in row
            ) + "]")
        pushes = []
        for i in range(len(tabs[d])):
            pushes.append(
                f"({dfa[d].get((i, 0), 0)},{dfa[d].get((i, 1), 0)})"
            )
        return f"⟨#[{','.join(edge_rows)}], #[{','.join(pushes)}]⟩"

    groups = [[] for _ in range(12)]
    right_size = len(tabs[1])
    for q, b, left, right in todo:
        groups[2 * q + b].append(right + right_size * left)
    group_code = ",\n    ".join(
        trie(sorted(values)) for values in groups
    )

    rows = []
    for index, code in enumerate(CODES):
        if code == 0:
            continue
        q, read = divmod(index, 2)
        value = code - 1
        write = (value >> 1) & 1
        moves_right = value & 1
        next_state = value >> 2
        rows.append(
            f"  | ({q},{bit(read)}) => some (some "
            f"⟨{bit(write)},{bit(moves_right)},{next_state}⟩)"
        )

    return f"""import TwoSidedAutomata
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
A 19-bit shift-register two-sided stack certificate for the first
remaining Raw10 Box27 12/19 row. The untrusted generator closes exactly
119 left-stack states, 213 right-stack states, and 2,856 joint states.
The joint relation has no F1 query. Lean independently checks every
push/pop edge and every abstract transition with \`check\`.
-/
namespace BB6.Agent49.Box27D12V19FirstFAR
open BB6Coverage

def table : PartialMachine := fun s => match s with
{chr(10).join(rows)}
  | _ => none

def cert : BB6.Agent4Automata.Cert :=
  ⟨{stack(0)}, {stack(1)}, #[
    {group_code}
  ]⟩

theorem checked : BB6.Agent4Automata.check table cert = true := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent4Automata.never table cert checked m hm

#print axioms checked
#print axioms never
end BB6.Agent49.Box27D12V19FirstFAR
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parent /
                        "Box27D12V19FirstFAR.lean")
    args = parser.parse_args()
    tabs, dfa, edges, todo = close()
    source = emit(tabs, dfa, edges, todo)
    args.output.write_text(source)
    print("left_stack_states", len(tabs[0]))
    print("right_stack_states", len(tabs[1]))
    print("reachable_joint_states", len(todo))
    print("lean_sha256", hashlib.sha256(source.encode()).hexdigest())
    print("output", args.output)


if __name__ == "__main__":
    main()
