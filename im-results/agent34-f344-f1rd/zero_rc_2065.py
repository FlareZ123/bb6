#!/usr/bin/env python3
"""Exact root recurrence and finite inductive language certificate for F1=0RC row 2065.

Only Python's standard library is needed. The trace proposes a language;
the finite product closure, not the trace length, establishes induction.
See ZeroRC2065.md for the source-table correspondence and proof.
"""
from collections import defaultdict, deque

TABLE = "1RB0RC0LA---1LD0RE1LE0LD1RF1LD1RA0RC"
SEED = ((8, 6),)
START, END = (-1, -1), (-2, -2)
WIDTH = 6


def root_step(word):
    """Return exact next root word and primitive transition count."""
    j = 0
    while j < len(word) and word[j][0] in (1, 2):
        j += 1
    prefix = word[:j]
    out = [(2, 3)] + [(r + a - 3, 3) for r, a in prefix]
    p, _ = out[-1]
    out[-1] = (p, 6)
    if j < len(word):
        r, a = word[j]
        assert r >= 4, ("B1 query", word)
        if r == 4:
            out[-1] = (p, 6 + a)
        else:
            out.append((r - 4, a))
        out.extend(word[j+1:])
    return tuple(out), 38 + sum(6*a + 2*r - 4 for r, a in prefix)


def infer_language():
    word = SEED
    grams = set()
    for _ in range(200):
        padded = (START,) * (WIDTH-1) + word + (END,)
        grams.update(padded[i:i+WIDTH] for i in range(len(padded)-WIDTH+1))
        word, _ = root_step(word)
    return grams


def transduce(pending, symbol):
    """Streaming transducer with one delayed pair; None means copy suffix."""
    if symbol == END:
        return ([(pending, 6), END] if pending is not None else [END]), None
    r, a = symbol
    assert r >= 1 and a >= 3
    if pending is None:
        return [symbol], None
    if r <= 2:
        return [(pending, 3)], r + a - 3
    assert r >= 4, ("forbidden zero run", symbol)
    if r == 4:
        return [(pending, 6+a)], None
    return [(pending, 6), (r-4, a)], None


def check_closure(grams):
    edges = defaultdict(set)
    for g in grams:
        assert len(g) == WIDTH
        assert g[-1] == END or (g[-1][0] >= 1 and g[-1][1] >= 3)
        edges[g[:-1]].add(g[-1])
    begin = (START,) * (WIDTH-1)
    # The initial word is admitted, including its terminal marker.
    ctx = begin
    for x in SEED + (END,):
        assert ctx + (x,) in grams
        ctx = (ctx + (x,))[1:]
    queue = deque([(begin, begin, 2)])
    seen = set()
    transitions = 0
    while queue:
        state = queue.popleft()
        if state in seen:
            continue
        seen.add(state)
        incoming, outgoing, pending = state
        for x in sorted(edges[incoming]):
            emitted, next_pending = transduce(pending, x)
            # Every emitted output symbol must follow an admitted output edge.
            out = outgoing
            for y in emitted:
                assert out + (y,) in grams, (state, x, y, out)
                out = (out + (y,))[1:]
            transitions += 1
            if x != END:
                queue.append(((incoming + (x,))[1:], out, next_pending))
    return len(seen), transitions


def encode(word):
    return [1]*4 + [bit for r, a in word for bit in [0]*r+[1]*a]


def raw_run(n, state):
    """Independent zipper with current cell at head of left list."""
    q, l, r = state
    l, r = list(l), list(r)
    for _ in range(n):
        bit = l[0] if l else 0
        move = TABLE[3*(2*q+bit):3*(2*q+bit)+3]
        assert move != "---", ("undefined B1", q, l, r)
        b, d, nq = int(move[0]), move[1], ord(move[2])-ord("A")
        if d == "R":
            l, r = [r[0] if r else 0, b]+l[1:], r[1:]
        else:
            l, r = l[1:], [b]+r
        q = nq
    return q, l, r


def check_raw_prefix():
    word = SEED
    state = raw_run(105, (0, [], []))
    assert state == (4, [], encode(word))
    total = 105
    for _ in range(200):
        word, cost = root_step(word)
        state = raw_run(cost, state)
        total += cost
        assert state == (4, [], encode(word))
    return total


if __name__ == "__main__":
    grams = infer_language()
    states, edges = check_closure(grams)
    assert len(grams) == 218 and states == 259
    print(f"6-grams={len(grams)} product_states={states} checked_edges={edges}")
    print(f"independent raw-prefix agreement through step {check_raw_prefix()}")
    print("INDUCTIVE WORD LANGUAGE CLOSED; no B1 query at any admitted root")
