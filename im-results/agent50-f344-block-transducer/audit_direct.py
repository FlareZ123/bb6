#!/usr/bin/env python3
"""Independent direct-tape audit of derive.py's four-cell transducer.

This intentionally parses the literal F344 table instead of importing the
transducer's RULES list.  It simulates each (state, offset, four-bit block)
on an ordinary four-cell tape window and checks that derive.transduce gives
the same halt/exit, cost, rewritten block, and outgoing control.
"""
from __future__ import annotations

import json
from collections import Counter

from derive import STATE_NAMES, transduce

TABLE = "1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF"


def parse_table(code: str):
    raw = code.replace("_", "")
    assert len(raw) == 36
    rules = []
    for i in range(0, 36, 3):
        token = raw[i:i + 3]
        if token == "---":
            rules.append(None)
        else:
            assert token[0] in "01" and token[1] in "LR" and token[2] in STATE_NAMES
            rules.append((int(token[0]), 1 if token[1] == "R" else -1,
                          STATE_NAMES.index(token[2])))
    return rules


RULES = parse_table(TABLE)


def direct_transduce(start_state: int, start_offset: int, start_block: int) -> dict:
    # Physical coordinate 0 is offset 0 (the scanned/rightmost cell);
    # offsets 1..3 are physical positions -1..-3.
    tape = { -i: (start_block >> (3 - i)) & 1 for i in range(4) }
    state = start_state
    head = -start_offset
    steps = 0

    def current_block() -> int:
        return sum(tape.get(-i, 0) << (3 - i) for i in range(4))

    while -3 <= head <= 0:
        old = tape.get(head, 0)
        rule = RULES[2 * state + old]
        if rule is None:
            return {
                "kind": "halt", "steps": steps, "new_block": f"{current_block():X}",
                "exit_side": "", "new_state": "", "new_offset": "",
                "halt_state": STATE_NAMES[state], "halt_offset": -head,
                "halt_bit": old,
            }
        write_bit, direction, next_state = rule
        tape[head] = write_bit
        state = next_state
        head += direction
        steps += 1

    if head > 0:
        return {
            "kind": "exit", "steps": steps, "new_block": f"{current_block():X}",
            "exit_side": "R", "new_state": STATE_NAMES[state], "new_offset": 3,
            "halt_state": "", "halt_offset": "", "halt_bit": "",
        }
    return {
        "kind": "exit", "steps": steps, "new_block": f"{current_block():X}",
        "exit_side": "L", "new_state": STATE_NAMES[state], "new_offset": 0,
        "halt_state": "", "halt_offset": "", "halt_bit": "",
    }


def main() -> None:
    counts = Counter()
    max_steps = 0
    halt_blocks = {}
    checked = 0

    for state in range(6):
        for offset in range(4):
            halted = []
            for block in range(16):
                direct = direct_transduce(state, offset, block)
                generated = transduce(state, offset, block)
                if direct != generated:
                    raise AssertionError(
                        f"mismatch {STATE_NAMES[state]}{offset}/{block:X}: "
                        f"direct={direct}, generated={generated}"
                    )
                counts[direct["kind"]] += 1
                max_steps = max(max_steps, direct["steps"])
                checked += 1
                if direct["kind"] == "halt":
                    halted.append(f"{block:X}")
            halt_blocks[f"{STATE_NAMES[state]}{offset}"] = "".join(halted)

    assert checked == 384
    assert counts == {"exit": 331, "halt": 53}
    assert max_steps == 13
    # These two examples distinguish the corrected table from the stale one.
    assert direct_transduce(3, 1, 9)["kind"] == "exit"
    assert direct_transduce(3, 1, 9)["steps"] == 4
    assert direct_transduce(0, 1, 1)["kind"] == "exit"
    assert direct_transduce(0, 1, 1)["steps"] == 8

    print(json.dumps({
        "table": TABLE,
        "checked_inputs": checked,
        "exits": counts["exit"],
        "halts": counts["halt"],
        "loops": 0,
        "max_steps": max_steps,
        "halt_blocks_by_control": halt_blocks,
        "regressions": {
            "D1_offset1_block9": direct_transduce(3, 1, 9),
            "A1_offset1_block1": direct_transduce(0, 1, 1),
        },
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
