#!/usr/bin/env python3
"""Build the exact F344 phase-3-pre-event to pump-window input."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from multi_phase import first, fullpre, bridge
from suffix_acceleration import SEED, word, hx
from gen_finite_calls import SEEDS

WIDTH = 8192
HEAD = 2048
ANCHOR_STEPS = 251_499_091
PUMP_ENTRY_STEPS = 35_699_765
EXPECTED_EVENT = 421_813_365_272_594_696
EXPECTED_HEAD_DELTA = 2481
EXPECTED_PRE = (
    "CDDCD9CD8DD98DCD99D8D9CDCDDDD5996658666596730C332C332C30CCB2CCB32CCB2CC32C330CC32C30CCB2CCCB2C3332CC30CB32618619C30C30C33332C32CB2C30C30C30CC30C30C30C3330C330CC32CB2CC32C30C330CB0C30CCB2C330CB30CCB0CB0C30C30C330C30C3332C332C30CCB30CB2C30CC30C30CCC30C30C30CC30C30CCB2CC30619"
)
PHASES = [
    (0, 10, 23_572_119_538, 101_008_052_767_169, 34_674_122, 1, 2),
    (1, 2, 1_654_991_712, 5_836_482_017_013_998, 1_137_809, 0, 4),
    (0, 4, 910_086_158_573, 82_249_544_293_431_259, 194_761, 0, 3),
    (0, 3, 30_698_655_160_586, EXPECTED_EVENT, None, None, None),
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

def phase3_start():
    s = word(SEED)
    mode, n = 0, 10
    step = ANCHOR_STEPS
    for phase, spec in enumerate(PHASES):
        mode0, n0, expected_calls, event_step, delta, next_mode, next_n = spec
        if (mode, n) != (mode0, n0):
            raise SystemExit(f"phase {phase}: controller mode mismatch {(mode, n)}")
        calls, success_cost, pre, ret = first(s)
        if calls != expected_calls or ret[0] != "wrong_return" or ret[1] != 11:
            raise SystemExit(f"phase {phase}: unexpected exceptional return {(calls, ret)}")
        n1, remaining, i, q, blocks, event_cost = fullpre(mode, n, calls, success_cost, pre)
        if n1 < n0 or step + event_cost != event_step:
            raise SystemExit(f"phase {phase}: event mismatch n={n1}, step={step + event_cost}")
        if phase == 3:
            if q != 12 or i != 29 or hx(blocks) != EXPECTED_PRE:
                raise SystemExit("phase-3 pre-event does not match the published exact block word")
            return blocks, i, q, event_step
        suffix, q2, i2, end_blocks = bridge(
            blocks, q, i, delta, next_mode, next_n, return_state=True
        )
        if suffix != word(SEEDS[phase + 1]):
            raise SystemExit(f"phase {phase}: bridge suffix disagrees with Phase{phase+1} seed")
        step = event_step + delta
        s, mode, n = suffix, next_mode, next_n
    raise SystemExit("phase-3 pre-event not reached")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input", type=Path)
    ap.add_argument("metadata", type=Path)
    args = ap.parse_args()
    blocks, i, q, event_step = phase3_start()
    tape, start_pos = tape_for(blocks, i, q)
    start_word = "".join(map(str, tape))
    end_head = HEAD + EXPECTED_HEAD_DELTA
    if end_head >= WIDTH:
        raise SystemExit("pump entry head outside the selected finite window")
    args.input.write_text(
        f"{WIDTH} {HEAD} {q // 4} {PUMP_ENTRY_STEPS} {start_word}\n"
    )
    metadata = {
        "phase": 3,
        "width": WIDTH,
        "head": HEAD,
        "state": q // 4,
        "steps": PUMP_ENTRY_STEPS,
        "start_q": q // 4,
        "start_h": HEAD,
        "start_word": start_word,
        "event_step": event_step,
        "start_block_index": i,
        "start_offset": q % 4,
        "start_pos": start_pos,
        "end_q": 1,
        "end_h": end_head,
        "expected_head_delta": EXPECTED_HEAD_DELTA,
        "pump_window_hex": "0259986619866586596659965930C330C338619",
    }
    args.metadata.write_text(json.dumps(metadata, indent=2) + "\n")
    print(
        f"pump entry: event={event_step}, start=(q={q},i={i}), "
        f"steps={PUMP_ENTRY_STEPS}, head={HEAD}->{end_head}, width={WIDTH}"
    )

if __name__ == "__main__":
    main()
