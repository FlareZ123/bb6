#!/usr/bin/env python3
"""Reproduce the D116 F1-hole ternary-counter experiments.

This is a deterministic simulator, not a proof. It checks six residual
one-hole tables, their clean growing configurations, and the observed
recursive gap-vector grammar.
"""
from __future__ import annotations

import json

VARIANTS = [
    ("A1=0LC, B1=0LA", "1RB0LC1RC0LA0RD1RF0LD1LE0RF0LE1RA---"),
    ("A1=0LC, B1=1RB", "1RB0LC1RC1RB0RD1RF0LD1LE0RF0LE1RA---"),
    ("A1=0LE, B1=1RB", "1RB0LE1RC1RB0RD1RF0LD1LE0RF0LE1RA---"),
    ("A1=1LA, B1=1RB", "1RB1LA1RC1RB0RD1RF0LD1LE0RF0LE1RA---"),
    ("A1=1RA, B1=1RB", "1RB1RA1RC1RB0RD1RF0LD1LE0RF0LE1RA---"),
    ("A1=1LB, B1=1RB", "1RB1LB1RC1RB0RD1RF0LD1LE0RF0LE1RA---"),
]


def parse_table(source: str):
    if len(source) != 36:
        raise ValueError(f"expected 36 transition characters, got {len(source)}")
    table = []
    for offset in range(0, 36, 3):
        code = source[offset:offset + 3]
        if code == "---":
            table.append(None)
            continue
        write = int(code[0])
        delta = 1 if code[1] == "R" else -1
        next_state = ord(code[2]) - ord("A")
        if not 0 <= next_state < 6:
            raise ValueError(f"bad next state in {code}")
        table.append((write, delta, next_state))
    if sum(item is None for item in table) != 1 or table[-1] is not None:
        raise ValueError("expected the sole missing transition at F1")
    return table


def apply(table, state, head, tape):
    bit = tape.get(head, 0)
    instruction = table[2 * state + bit]
    if instruction is None:
        return None
    write, delta, next_state = instruction
    if write:
        tape[head] = 1
    else:
        tape.pop(head, None)
    return next_state, head + delta


def blank_prefix(table, limit):
    tape = {}
    state = head = 0
    max_head = 0
    min_head = 0
    for step in range(limit):
        bit = tape.get(head, 0)
        result = apply(table, state, head, tape)
        if result is None:
            return {
                "hole_step": step,
                "state": "ABCDEF"[state],
                "symbol": bit,
                "ones": len(tape),
            }
        state, head = result
        max_head = max(max_head, head)
        min_head = min(min_head, head)
    return {
        "hole_step": None,
        "steps": limit,
        "min_head": min_head,
        "max_head": max_head,
        "ones": len(tape),
    }


def entry_to_first_clean(table, limit=100_000):
    tape = {}
    state = head = 0
    for step in range(limit):
        if state == 0 and set(tape) == set(range(head - 5, head)):
            return {"steps": step, "head": head}
        bit = tape.get(head, 0)
        result = apply(table, state, head, tape)
        if result is None:
            return {"hole_step": step, "state": "ABCDEF"[state], "symbol": bit}
        state, head = result
    return {"limit": limit}


def children(gaps):
    a, *tail = gaps
    return [
        [a + 4, *tail],
        [1, a + 2, *tail],
        [2, a + 1, *tail],
    ]


def expand(level):
    return [child for parent in level for child in children(parent)]


def expected_counter(level):
    first = [[5], [1, 3], [2, 2]]
    second = [[6], [1, 4], [2, 3]]
    for _ in range(1, level):
        first = expand(first)
        second = expand(second)
    return first + second


def run_clean_family(table, n, limit=1_000_000):
    """Run C_n to C_(n+1), collecting state-A gap vectors with left=[1]."""
    left_length = 4 * n + 1
    tape = {cell: 1 for cell in range(-left_length, 0)}
    target = set(range(-left_length, 4))
    state = 0
    head = 0
    counter = []

    for step in range(limit):
        if state == 0:
            if head == 4 and set(tape) == target:
                return {"steps": step, "counter": counter}

            if head not in tape:
                left_ones = sorted(cell for cell in tape if cell < head)
                right_ones = sorted(cell for cell in tape if cell > head)
                if left_ones == [head - 1] and right_ones:
                    gaps = []
                    cursor = head
                    for cell in right_ones:
                        gaps.append(cell - cursor)
                        cursor = cell + 1
                    counter.append(gaps)

        bit = tape.get(head, 0)
        result = apply(table, state, head, tape)
        if result is None:
            return {
                "hole_step": step,
                "state": "ABCDEF"[state],
                "symbol": bit,
                "counter": counter,
            }
        state, head = result

    return {"limit": limit, "counter": counter}


def main():
    rows = []
    for name, source in VARIANTS:
        table = parse_table(source)
        entry = entry_to_first_clean(table)
        prefix = blank_prefix(table, 200_000)
        assert "steps" in entry, (name, entry)
        assert prefix["hole_step"] is None, (name, prefix)

        costs = []
        grammar_checks = []
        for n in range(1, 5):
            run = run_clean_family(table, n)
            assert "steps" in run, (name, n, run)
            costs.append(run["steps"])
            if n <= 3:
                expected = expected_counter(n)
                assert run["counter"] == expected, (
                    name, n, run["counter"], expected
                )
                grammar_checks.append({
                    "level": n,
                    "counter_states": len(run["counter"]),
                    "expected_states": 2 * (3 ** n),
                    "matches_recursive_grammar": True,
                })

        base = costs[0] + 4
        assert all(costs[i] == 3 * costs[i - 1] + 8
                   for i in range(1, len(costs))), (name, costs)
        assert costs == [base * (3 ** i) - 4 for i in range(4)], (name, costs)

        rows.append({
            "variant": name,
            "table": source,
            "blank_to_C1": entry,
            "blank_prefix_200000": prefix,
            "clean_transition_costs_Cn_to_Cn1": costs,
            "cost_formula": f"{base}*3^(n-1)-4",
            "counter_grammar": grammar_checks,
        })

    result = {
        "status": "simulation-only; no Lean NeverHalts theorem claimed",
        "clean_family": "state A, left=1^(4n+1), current/right blank",
        "counter_gap_children": {
            "child0": "[a+4] ++ tail",
            "child1": "[1,a+2] ++ tail",
            "child2": "[2,a+1] ++ tail",
        },
        "base_counter_groups": {
            "A": [[5], [1, 3], [2, 2]],
            "B": [[6], [1, 4], [2, 3]],
        },
        "variants": rows,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
