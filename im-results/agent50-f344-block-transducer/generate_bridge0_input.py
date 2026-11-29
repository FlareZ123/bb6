#!/usr/bin/env python3
"""Build an exact bounded-tape input for the first F344 inter-phase bridge."""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from multi_phase import first, fullpre, bridge
from suffix_acceleration import SEED, word
from gen_finite_calls import SEEDS

WIDTH = 4096
HEAD = 2048
ANCHOR_STEPS = 251_499_091
PHASE0_CALLS = 23_572_119_538
PHASE0_EVENT = 101_008_052_767_169
BRIDGE0_STEPS = 34_674_122

def tape_for(blocks, base_head, start_i, start_q):
    tape = [0] * WIDTH
    start_pos = -4 * start_i - (start_q % 4)
    touched = []
    for j, value in enumerate(blocks):
        if not 0 <= value < 16:
            raise SystemExit(f"invalid block value {value} at {j}")
        for offset in range(4):
            index = HEAD + (-4 * j - offset - start_pos)
            if not 0 <= index < WIDTH:
                raise SystemExit(f"block {j} offset {offset} maps outside tape: {index}")
            bit = (value >> (3 - offset)) & 1
            tape[index] = bit
            if bit:
                touched.append(index)
    return tape, start_pos, touched

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("input", type=Path)
    ap.add_argument("metadata", type=Path)
    args = ap.parse_args()

    initial = word(SEED)
    calls, success_cost, pre, ret = first(initial)
    if calls != PHASE0_CALLS or ret[0] != "wrong_return" or ret[1] != 11:
        raise SystemExit(f"unexpected phase-zero exceptional return: {(calls, ret)}")
    n, remaining, i, q, blocks, event_cost = fullpre(0, 10, calls, success_cost, pre)
    if n != 10 or q != 12 or ANCHOR_STEPS + event_cost != PHASE0_EVENT:
        raise SystemExit(f"unexpected phase-zero event state: {(n, i, q, event_cost)}")
    suffix, q2, i2, end_blocks = bridge(blocks, q, i, BRIDGE0_STEPS, 0, 10, return_state=True)
    expected_next = word(SEEDS[1])
    if suffix != expected_next:
        raise SystemExit("bridge-zero suffix disagrees with Phase1Calls seed")

    start_tape, start_pos, start_ones = tape_for(blocks, HEAD, i, q)
    end_tape, _, end_ones = tape_for(
        [end_blocks.get(j, 0) for j in range(max(end_blocks.keys(), default=-1) + 1)],
        HEAD, i, q
    )
    end_pos = -4 * i2 - (q2 % 4)
    end_head = HEAD + end_pos - start_pos
    if not 0 <= end_head < WIDTH:
        raise SystemExit(f"bridge-zero endpoint head outside tape: {end_head}")
    start_word = "".join(map(str, start_tape))
    end_word = "".join(map(str, end_tape))
    args.input.write_text(f"{WIDTH} {HEAD} {q // 4} {BRIDGE0_STEPS} {start_word}\n")
    metadata = {
        "width": WIDTH,
        "head": HEAD,
        "state": q // 4,
        "steps": BRIDGE0_STEPS,
        "start_q": q // 4,
        "start_h": HEAD,
        "start_word": start_word,
        "end_q": q2 // 4,
        "end_h": end_head,
        "end_word": end_word,
        "start_block_index": i,
        "start_offset": q % 4,
        "end_block_index": i2,
        "end_offset": q2 % 4,
        "start_pos": start_pos,
        "end_pos": end_pos,
        "phase0_event": PHASE0_EVENT,
        "phase1_seed_blocks": suffix,
        "phase1_seed_with_sentinel": suffix + [0],
        "start_nonzero_cells": len(start_ones),
        "end_nonzero_cells": len(end_ones),
    }
    args.metadata.write_text(json.dumps(metadata, indent=2) + "\n")
    print(f"bridge0: event={PHASE0_EVENT} start=(q={q},i={i}) end=(q={q2},i={i2}) "
          f"steps={BRIDGE0_STEPS} head={HEAD}->{end_head} width={WIDTH}")
    print(f"phase1 suffix blocks={len(suffix)} nonzero bits={len(end_ones)}")

if __name__ == "__main__":
    main()
