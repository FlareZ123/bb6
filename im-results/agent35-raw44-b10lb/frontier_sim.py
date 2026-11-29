#!/usr/bin/env python3
"""Reproduce finite-trace observations for the Raw44 A1-variant family.

This is an empirical simulator, not a proof. It records when the head reaches
a new leftmost cell and the tape word visible from that frontier.
"""
import argparse
import json

TABLES = {
    678: "1RB0LE_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---",
    679: "1RB0RD_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---",
    680: "1RB1LC_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---",
    682: "1RB1RA_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---",
    683: "1RB1RC_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---",
}
STATES = "ABCDEF"


def parse(table):
    groups = table.split("_")
    assert len(groups) == 6 and all(len(x) == 6 for x in groups)
    trans = []
    for group in groups:
        row = []
        for bit in range(2):
            code = group[3 * bit:3 * bit + 3]
            if code == "---":
                row.append(None)
            else:
                row.append((int(code[0]), 1 if code[1] == "R" else -1,
                            STATES.index(code[2])))
        trans.append(row)
    return trans


def simulate(table, max_steps):
    trans = parse(table)
    tape = {}
    head = state = steps = 0
    min_head = max_head = 0
    counts = [0] * 6
    first_a1 = first_f1 = None
    halt = None
    events = []

    while steps < max_steps:
        bit = tape.get(head, 0)
        counts[state] += 1
        if state == 0 and bit == 1 and first_a1 is None:
            first_a1 = steps
        if state == 5 and bit == 1 and first_f1 is None:
            first_f1 = steps
        rule = trans[state][bit]
        if rule is None:
            halt = {"step": steps, "state": STATES[state],
                    "bit": bit, "head": head}
            break
        write, direction, next_state = rule
        if write:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += direction
        state = next_state
        steps += 1
        if head < min_head:
            min_head = head
            word = "".join(str(tape.get(pos, 0))
                           for pos in range(min_head, max_head + 1))
            events.append({
                "step": steps, "min": min_head, "max": max_head,
                "state": STATES[state], "length": len(word),
                "ones": word.count("1"), "prefix": word[:80],
                "suffix": word[-30:],
            })
        if head > max_head:
            max_head = head

    intervals = [b["step"] - a["step"] for a, b in zip(events, events[1:])]
    return {
        "steps": steps, "halt": halt, "first_A1_read": first_a1,
        "first_F1_read": first_f1, "state_visits": dict(zip(STATES, counts)),
        "min_head": min_head, "max_head": max_head,
        "nonzero_cells": len(tape), "frontier_event_count": len(events),
        "frontier_intervals_first": intervals[:30],
        "frontier_intervals_last": intervals[-30:],
        "frontier_events_first": events[:25],
        "frontier_events_last": events[-25:],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, default=1_000_000)
    parser.add_argument("--ids", type=int, nargs="*", default=list(TABLES))
    args = parser.parse_args()
    result = {
        "max_steps": args.steps,
        "tables": {
            str(i): {"table": TABLES[i], **simulate(TABLES[i], args.steps)}
            for i in args.ids
        },
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
