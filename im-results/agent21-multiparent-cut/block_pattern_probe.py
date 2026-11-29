#!/usr/bin/env python3
"""Appendix-D-style tape block compression probe for the Raw17 F1 branches.

Exploratory only: outputs empirical pattern/exponent transitions, not proofs.
Compression follows the greedy repeated-block score and one-step lookahead
described in Dos Santos et al., arXiv:2610.22603, Appendix D.
"""
from __future__ import annotations
import argparse
import json
from collections import defaultdict

BASE = "1RB---1RC0LC1LB0RD0RD0LE0RF---1LE---"
STATES = "ABCDEF"

def parse_table(text: str):
    assert len(text) == 36
    table = []
    for i in range(12):
        token = text[3 * i:3 * i + 3]
        if token == "---":
            table.append(None)
        else:
            table.append((int(token[0]), token[1], STATES.index(token[2])))
    return table

def best_block(seq: list[int], k: int):
    if not seq:
        return (), 0
    best = (seq[0],)
    best_n = 1
    best_score = 0.0
    for length in range(1, min(len(seq), k // 2) + 1):
        block = tuple(seq[:length])
        n = 1
        while (n + 1) * length <= len(seq) and tuple(seq[n * length:(n + 1) * length]) == block:
            n += 1
        score = n / length
        # Strict comparison preserves the shorter block on a score tie.
        if score > best_score:
            best, best_n, best_score = block, n, score
    return best, best_n

def compress(seq: list[int], k: int):
    remaining = seq
    result = []
    while remaining:
        block, n = best_block(remaining, k)
        full_length = n * len(block)
        if n >= 2 and full_length < len(remaining):
            next_block, next_n = best_block(remaining[full_length:], k)
            full_coverage = full_length + next_n * len(next_block)
            short_length = full_length - len(block)
            short_block, short_n = best_block(remaining[short_length:], k)
            short_coverage = short_length + short_n * len(short_block)
            if short_coverage > full_coverage:
                n -= 1
        result.append((block, n))
        remaining = remaining[n * len(block):]
    return result

def compress_configuration(ones: set[int], head: int, state: int, direction: str, k: int):
    left_boundary = head - (1 if direction == "R" else 0)
    right_boundary = head + (0 if direction == "R" else 1)
    left_ones = [p for p in ones if p <= left_boundary]
    right_ones = [p for p in ones if p >= right_boundary]
    left = []
    right = []
    if left_ones:
        for p in range(min(left_ones), left_boundary + 1):
            left.append(int(p in ones))
    if right_ones:
        for p in range(max(right_ones), right_boundary - 1, -1):
            right.append(int(p in ones))
    lc = compress(left, k)
    rc = compress(right, k)
    pattern = (
        tuple(block for block, _ in lc),
        state,
        direction,
        tuple(block for block, _ in rc),
    )
    exponents = (tuple(n for _, n in lc), tuple(n for _, n in rc))
    return pattern, exponents

def probe(move: str, steps: int, k: int, sample_stride: int, top: int):
    table = parse_table(BASE)
    table[11] = (int(move[0]), move[1], STATES.index(move[2]))
    ones: set[int] = set()
    state = 0
    head = 0
    direction = "R"
    patterns = defaultdict(list)
    for step in range(steps):
        if step % sample_stride == 0:
            pattern, exponents = compress_configuration(ones, head, state, direction, k)
            patterns[pattern].append((step, exponents))
        symbol = int(head in ones)
        transition = table[2 * state + symbol]
        if transition is None:
            return {"move": move, "status": "unassigned", "step": step,
                    "query": STATES[state] + str(symbol), "head": head,
                    "patterns_seen": len(patterns)}
        write, direction, next_state = transition
        if write:
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if direction == "R" else -1
        state = next_state
    ranked = sorted(patterns.items(), key=lambda item: len(item[1]), reverse=True)
    summaries = []
    for pattern, occurrences in ranked[:top]:
        exponents = [item[1] for item in occurrences]
        deltas = []
        for before, after in zip(exponents, exponents[1:]):
            left_delta = tuple(b - a for a, b in zip(before[0], after[0]))
            right_delta = tuple(b - a for a, b in zip(before[1], after[1]))
            deltas.append((left_delta, right_delta))
        distinct_deltas = sorted({repr(delta) for delta in deltas})
        summaries.append({
            "pattern": {
                "left_blocks": ["".join(map(str, block)) for block in pattern[0]],
                "state": STATES[pattern[1]],
                "direction": pattern[2],
                "right_blocks": ["".join(map(str, block)) for block in pattern[3]],
            },
            "occurrences": len(occurrences),
            "first_occurrences": [
                {"step": step, "exponents": exponents}
                for step, exponents in occurrences[:8]
            ],
            "distinct_successor_deltas": distinct_deltas[:12],
        })
    return {"move": move, "status": "sampled", "steps": steps,
            "head": head, "ones": len(ones), "patterns_seen": len(patterns),
            "frequent_patterns": summaries}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, default=1200)
    parser.add_argument("--k", type=int, default=16)
    parser.add_argument("--sample-stride", type=int, default=1)
    parser.add_argument("--top", type=int, default=12)
    parser.add_argument("--moves", nargs="*", default=None)
    args = parser.parse_args()
    moves = args.moves or [f"{w}{d}{q}" for w in "01" for d in "LR" for q in STATES]
    print(json.dumps([probe(m, args.steps, args.k, args.sample_stride, args.top)
                      for m in moves], indent=2))

if __name__ == "__main__":
    main()
