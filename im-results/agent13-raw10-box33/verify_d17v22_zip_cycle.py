#!/usr/bin/env python3
"""Independent finite simulation of the D17V22 record-13 zipper cycle.

The Lean certificate is Box33D17V22Cycle.lean. This script independently
checks the concrete 9078-step entry and three repetitions of its 444-step
tape-insertion block under the repository's 1..24 action encoding.
"""

TABLE = [8, 14, 11, 18, 1, 13, 17, 6, 22, 11, 4, 0]
ENTRY_STEPS = 9078
PERIOD = 444
BOUNDARY = 51
INSERTED_WORD = "0101010010"


class Machine:
    def __init__(self):
        self.state = 0
        self.head = 0
        self.ones = set()
        self.steps = 0

    def step(self):
        symbol = 1 if self.head in self.ones else 0
        code = TABLE[2 * self.state + symbol]
        if code == 0:
            raise AssertionError(f"machine halted at step {self.steps}")
        action = code - 1
        write = (action >> 1) & 1
        direction = action & 1
        self.state = action >> 2
        if write:
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += 1 if direction else -1
        self.steps += 1


def check_one_cycle(machine):
    before_state = machine.state
    before_head = machine.head
    before_ones = set(machine.ones)
    min_head = max_head = before_head

    for _ in range(PERIOD):
        machine.step()
        min_head = min(min_head, machine.head)
        max_head = max(max_head, machine.head)

    shift = machine.head - before_head
    assert machine.state == before_state, "control state did not recur"
    assert shift == 10, f"expected a 10-cell right shift, got {shift}"
    assert min_head >= BOUNDARY, "head crossed the fixed left boundary"

    left_before = {x for x in before_ones if x < BOUNDARY}
    left_after = {x for x in machine.ones if x < BOUNDARY}
    assert left_before == left_after, "tape left of boundary changed"

    inserted = "".join(
        "1" if BOUNDARY + i in machine.ones else "0"
        for i in range(shift)
    )
    assert inserted == INSERTED_WORD, f"wrong inserted word: {inserted}"

    shifted_old_suffix = {
        x + shift for x in before_ones if x >= BOUNDARY
    }
    new_suffix = {
        x for x in machine.ones if x >= BOUNDARY + shift
    }
    assert shifted_old_suffix == new_suffix, "old suffix did not shift exactly"

    return {
        "cycle": machine.steps,
        "state": machine.state,
        "start_head": before_head,
        "end_head": machine.head,
        "min_head": min_head,
        "max_head": max_head,
        "shift": shift,
        "inserted_word": inserted,
        "ones_before": len(before_ones),
        "ones_after": len(machine.ones),
    }


def main():
    machine = Machine()
    for _ in range(ENTRY_STEPS):
        machine.step()

    assert machine.state == 1, f"expected state B (1), got {machine.state}"
    assert machine.head == 56, f"expected entry head 56, got {machine.head}"

    print(f"entry: step={machine.steps}, state=B, head={machine.head}, ones={len(machine.ones)}")
    for _ in range(3):
        result = check_one_cycle(machine)
        print(result)

    prefix = "".join(
        "1" if BOUNDARY + i in machine.ones else "0"
        for i in range(3 * len(INSERTED_WORD))
    )
    assert prefix == INSERTED_WORD * 3
    print(f"three-cycle prefix at boundary {BOUNDARY}: {prefix}")
    print(f"verified recurrence: state=B, head={56 + 30}, step={ENTRY_STEPS + 3 * PERIOD}")


if __name__ == "__main__":
    main()
