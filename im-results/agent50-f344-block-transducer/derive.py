#!/usr/bin/env python3
"""Derive the exact 4-cell block transducer for the F344 partial machine.

Block orientation matches SparseZipper.Z.l: offset 0 is the scanned cell,
offsets 1,2,3 proceed to the left. A block's conventional hexadecimal value
stores those four bits from most significant (offset 0) to least significant
(offset 3). Physical L increments the offset; physical R decrements it.

Run from the repository root:
    python3 im-results/agent50-f344-block-transducer/derive.py > f344-block-transducer.csv

The script enumerates all 6 * 4 * 16 = 384 (state, offset, block) inputs.
It stops when the head exits the current block or encounters the undefined
D1 transition. A repeated within-block configuration is treated as an error.
"""

from __future__ import annotations

import csv
import json
import sys

# Each defined entry is (write_bit, physical_direction, next_state), with
# states A..F encoded 0..5 and directions L=-1, R=+1.
RULES = [
    (1, +1, 1), (0, +1, 2),  # A0, A1
    (0, -1, 0), (0, -1, 2),  # B0, B1
    (1, -1, 3), (0, +1, 1),  # C0, C1
    (1, -1, 4), None,        # D0, D1 (undefined)
    (1, +1, 5), (0, -1, 1),  # E0, E1
    (1, +1, 0), (0, +1, 5),  # F0, F1
]

STATE_NAMES = "ABCDEF"


def bits_of(block: int) -> list[int]:
    return [(block >> 3) & 1, (block >> 2) & 1, (block >> 1) & 1, block & 1]


def block_value(bits: list[int]) -> int:
    return (bits[0] << 3) | (bits[1] << 2) | (bits[2] << 1) | bits[3]


def transduce(start_state: int, start_offset: int, start_block: int) -> dict:
    state = start_state
    offset = start_offset
    bits = bits_of(start_block)
    seen: set[tuple[int, int, tuple[int, ...]]] = set()
    steps = 0

    while True:
        current_block = block_value(bits)
        if offset < 0:
            return {
                "kind": "exit", "steps": steps, "new_block": f"{current_block:X}",
                "exit_side": "R", "new_state": STATE_NAMES[state],
                "new_offset": 3, "halt_state": "", "halt_offset": "",
                "halt_bit": "",
            }
        if offset > 3:
            return {
                "kind": "exit", "steps": steps, "new_block": f"{current_block:X}",
                "exit_side": "L", "new_state": STATE_NAMES[state],
                "new_offset": 0, "halt_state": "", "halt_offset": "",
                "halt_bit": "",
            }

        key = (state, offset, tuple(bits))
        if key in seen:
            return {
                "kind": "loop", "steps": steps, "new_block": f"{current_block:X}",
                "exit_side": "", "new_state": "", "new_offset": "",
                "halt_state": "", "halt_offset": "", "halt_bit": "",
            }
        seen.add(key)

        old_bit = bits[offset]
        rule = RULES[2 * state + old_bit]
        if rule is None:
            return {
                "kind": "halt", "steps": steps, "new_block": f"{current_block:X}",
                "exit_side": "", "new_state": "", "new_offset": "",
                "halt_state": STATE_NAMES[state], "halt_offset": offset,
                "halt_bit": old_bit,
            }

        write_bit, direction, next_state = rule
        bits[offset] = write_bit
        state = next_state
        offset += -1 if direction == +1 else +1
        steps += 1


def main() -> None:
    fields = [
        "start_state", "start_offset", "start_block", "kind", "steps",
        "new_block", "exit_side", "new_state", "new_offset",
        "halt_state", "halt_offset", "halt_bit",
    ]
    rows = []
    for state in range(6):
        for offset in range(4):
            for block in range(16):
                result = transduce(state, offset, block)
                if result["kind"] == "loop":
                    raise AssertionError(
                        f"within-block cycle at {STATE_NAMES[state]}{offset}/{block:X}"
                    )
                rows.append({
                    "start_state": STATE_NAMES[state],
                    "start_offset": offset,
                    "start_block": f"{block:X}",
                    **result,
                })

    exits = [r for r in rows if r["kind"] == "exit"]
    halts = [r for r in rows if r["kind"] == "halt"]
    summary = {
        "inputs": len(rows),
        "exits": len(exits),
        "halts": len(halts),
        "loops": len(rows) - len(exits) - len(halts),
        "max_steps": max(r["steps"] for r in rows),
        "halt_blocks_by_control": {
            f"{state}{offset}": "".join(
                r["start_block"] for r in halts
                if r["start_state"] == state and r["start_offset"] == offset
            )
            for state in STATE_NAMES for offset in range(4)
        },
    }
    # This census was independently replayed both by the block transducer
    # and by a direct four-cell tape simulator.  Keep the exact per-control
    # halt sets here so a stale summary cannot silently support a proof.
    assert summary == {
        "inputs": 384,
        "exits": 331,
        "halts": 53,
        "loops": 0,
        "max_steps": 13,
        "halt_blocks_by_control": {
            "A0": "", "A1": "", "A2": "", "A3": "",
            "B0": "AB", "B1": "5D", "B2": "", "B3": "",
            "C0": "4567", "C1": "23ABEF", "C2": "1579DF", "C3": "",
            "D0": "89ABCDEF", "D1": "4567CDEF", "D2": "2367ABEF",
            "D3": "13579BDF", "E0": "D", "E1": "", "E2": "", "E3": "",
            "F0": "", "F1": "", "F2": "", "F3": "",
        },
    }, summary

    writer = csv.DictWriter(sys.stdout, fieldnames=fields)
    writer.writeheader()
    writer.writerows(rows)
    print(json.dumps(summary, indent=2), file=sys.stderr)


if __name__ == "__main__":
    main()
