#!/usr/bin/env python3
"""Exploratory periodic-read probe for the Raw17 F1 split.

This is a simulator/heuristic, not a proof. It records state-symbol reads and
head displacement for each of the 24 F1 assignments, looking for an eventual
periodic read word that can seed a BlockFAR certificate.
"""
import json

BASE = "1RB---1RC0LC1LB0RD0RD0LE0RF---1LE---"
STATES = "ABCDEF"

def parse_table(text):
    assert len(text) == 36
    out = []
    for i in range(12):
        token = text[3*i:3*i+3]
        if token == "---":
            out.append(None)
        else:
            out.append((int(token[0]), token[1], STATES.index(token[2])))
    return out

def probe(f1_move, limit=5000, max_prefix=100, max_period=60):
    table = parse_table(BASE)
    table[11] = (int(f1_move[0]), f1_move[1], STATES.index(f1_move[2]))
    ones = set()
    state = 0
    head = 0
    reads = []
    heads = []
    for step in range(limit):
        symbol = int(head in ones)
        tr = table[2 * state + symbol]
        if tr is None:
            return {"move": f1_move, "status": "unassigned", "step": step,
                    "query": STATES[state] + str(symbol), "head": head}
        reads.append((state, symbol))
        heads.append(head)
        write, direction, next_state = tr
        if write:
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if direction == "R" else -1
        state = next_state
    for prefix in range(max_prefix + 1):
        for period in range(1, max_period + 1):
            end = prefix + 10 * period
            if end > len(reads):
                continue
            if all(reads[i] == reads[i - period] for i in range(prefix + period, end)):
                word = " ".join(STATES[q] + str(b) for q, b in reads[prefix:prefix+period])
                return {"move": f1_move, "status": "periodic-read-word",
                        "prefix": prefix, "period": period,
                        "head_shift": heads[prefix + period] - heads[prefix],
                        "read_word": word, "sample_steps": limit,
                        "head_after_sample": head, "ones_after_sample": len(ones)}
    return {"move": f1_move, "status": "no-period-found",
            "sample_steps": limit, "head_after_sample": head,
            "ones_after_sample": len(ones)}

def main():
    moves = [f"{w}{d}{q}" for w in "01" for d in "LR" for q in STATES]
    print(json.dumps([probe(move) for move in moves], indent=2))

if __name__ == "__main__":
    main()
