#!/usr/bin/env python3
"""Reproduce the first undefined read for the Raw133 E0=0RD/D1=1LA child."""

STATES = "ABCDEF"
TABLE = {
    (0, 0): "1RB",  # A0
    (1, 0): "1RC",  # B0
    (2, 0): "0RD",  # C0
    (3, 0): "1LE",  # D0
    (3, 1): "1LA",  # D1
    (4, 0): "0RD",  # E0
}


def first_hole():
    tape = {}
    state = 0
    head = 0
    step = 0
    while True:
        symbol = tape.get(head, 0)
        slot = (state, symbol)
        if slot not in TABLE:
            return step, f"{STATES[state]}{symbol}", state * 2 + symbol
        instruction = TABLE[slot]
        write = int(instruction[0])
        direction = -1 if instruction[1] == "L" else 1
        next_state = STATES.index(instruction[2])
        if write:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += direction
        state = next_state
        step += 1


if __name__ == "__main__":
    result = first_hole()
    print({"step": result[0], "slot": result[1], "slot_index": result[2]})
    assert result == (7, "B1", 3)
