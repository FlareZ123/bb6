#!/usr/bin/env python3
"""Generate an exact bounded-tape input for F344 bridge 1 or 2.

The accelerated controller computes the candidate endpoints; the independent
hierarchical replay then checks the literal primitive block transitions.
"""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from multi_phase import first, fullpre, bridge
from suffix_acceleration import SEED, word
from gen_finite_calls import SEEDS

WIDTH = 4096
HEAD = 2048
ANCHOR_STEPS = 251_499_091
PHASES = [
    # mode, starting n, successful G calls, absolute pre-event step,
    # bridge length, next mode, next n
    (0, 10, 23_572_119_538, 101_008_052_767_169, 34_674_122, 1, 2),
    (1, 2, 1_654_991_712, 5_836_482_017_013_998, 1_137_809, 0, 4),
    (0, 4, 910_086_158_573, 82_249_544_293_431_259, 194_761, 0, 3),
]

def tape_for(blocks, start_i, start_q):
    tape = [0] * WIDTH
    start_pos = -4 * start_i - (start_q % 4)
    items = blocks.items() if isinstance(blocks, dict) else enumerate(blocks)
    for j, value in items:
        if not 0 <= value < 16:
            raise SystemExit(f"invalid block value {value} at {j}")
        for offset in range(4):
            index = HEAD + (-4 * j - offset - start_pos)
            if not 0 <= index < WIDTH:
                raise SystemExit(f"block {j} offset {offset} maps outside tape: {index}")
            tape[index] = (value >> (3 - offset)) & 1
    return tape, start_pos

def make_bridge(target):
    s = word(SEED)
    mode, n = 0, 10
    step = ANCHOR_STEPS
    for phase, spec in enumerate(PHASES[:target + 1]):
        mode0, n0, expected_calls, event_step, delta, next_mode, next_n = spec
        if (mode, n) != (mode0, n0):
            raise SystemExit(f"phase {phase}: controller mode mismatch {(mode, n)}")
        calls, success_cost, pre, ret = first(s)
        if calls != expected_calls or ret[0] != "wrong_return" or ret[1] != 11:
            raise SystemExit(f"phase {phase}: unexpected exceptional return {(calls, ret)}")
        n1, remaining, i, q, blocks, event_cost = fullpre(mode, n, calls, success_cost, pre)
        if n1 < n0 or step + event_cost != event_step:
            raise SystemExit(f"phase {phase}: event mismatch n={n1}, step={step + event_cost}")
        suffix, q2, i2, end_blocks = bridge(
            blocks, q, i, delta, next_mode, next_n, return_state=True
        )
        expected_suffix = word(SEEDS[phase + 1])
        if suffix != expected_suffix:
            raise SystemExit(f"phase {phase}: bridge suffix disagrees with Phase{phase+1} seed")
        if phase == target:
            return {
                "phase": phase,
                "mode": mode,
                "n": n1,
                "event_step": event_step,
                "steps": delta,
                "start_i": i,
                "start_q_offset": q,
                "end_i": i2,
                "end_q_offset": q2,
                "start_blocks": blocks,
                "end_blocks": end_blocks,
                "next_mode": next_mode,
                "next_n": next_n,
                "next_suffix": suffix,
            }
        step = event_step + delta
        s, mode, n = suffix, next_mode, next_n
    raise SystemExit("target bridge not reached")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bridge", type=int, choices=(1, 2), help="bridge after phase 1 or 2")
    ap.add_argument("input", type=Path)
    ap.add_argument("metadata", type=Path)
    args = ap.parse_args()

    data = make_bridge(args.bridge)
    q, i = data["start_q_offset"], data["start_i"]
    q2, i2 = data["end_q_offset"], data["end_i"]
    start_tape, start_pos = tape_for(data["start_blocks"], i, q)
    end_tape, _ = tape_for(data["end_blocks"], i, q)
    end_pos = -4 * i2 - (q2 % 4)
    end_head = HEAD + end_pos - start_pos
    if not 0 <= end_head < WIDTH:
        raise SystemExit(f"bridge endpoint head outside tape: {end_head}")
    start_word = "".join(map(str, start_tape))
    end_word = "".join(map(str, end_tape))
    start_state, end_state = q // 4, q2 // 4
    args.input.write_text(
        f"{WIDTH} {HEAD} {start_state} {data['steps']} {start_word}\n"
    )
    metadata = {
        "phase": args.bridge,
        "width": WIDTH,
        "head": HEAD,
        "state": start_state,
        "steps": data["steps"],
        "start_q": start_state,
        "start_h": HEAD,
        "start_word": start_word,
        "end_q": end_state,
        "end_h": end_head,
        "end_word": end_word,
        "start_block_index": i,
        "start_offset": q % 4,
        "end_block_index": i2,
        "end_offset": q2 % 4,
        "start_pos": start_pos,
        "end_pos": end_pos,
        "event_step": data["event_step"],
        "frontier_n": data["n"],
        "next_mode": data["next_mode"],
        "next_n": data["next_n"],
        "next_suffix_blocks": data["next_suffix"],
    }
    args.metadata.write_text(json.dumps(metadata, indent=2) + "\n")
    print(
        f"bridge{args.bridge}: event={data['event_step']} "
        f"start=(q={q},i={i}) end=(q={q2},i={i2}) "
        f"steps={data['steps']} head={HEAD}->{end_head} width={WIDTH}"
    )

if __name__ == "__main__":
    main()
