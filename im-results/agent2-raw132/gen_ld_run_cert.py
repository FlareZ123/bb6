#!/usr/bin/env python3
"""Discover an exact run-prefix closure, without simulating a bounded orbit.
The Lean kernel separately proves this finite certificate implies inductive safety.
"""
from collections import defaultdict, deque
from itertools import product


def close(depth=3):
    edges = [defaultdict(set), defaultdict(set)]
    waiting = [defaultdict(set), defaultdict(set)]
    for e in edges:
        e[()].add(())
    states = {((), ())}
    queue = deque(states)

    def add(l, r):
        s = (l, r)
        if s not in states:
            states.add(s)
            queue.append(s)

    def pop(side, prefix, state):
        waiting[side][prefix].add(state)
        return tuple(edges[side][prefix])

    def push(side, word, tail):
        for x in reversed(word):
            p = (x,) + tail[:depth - 1]
            if tail not in edges[side][p]:
                edges[side][p].add(tail)
                queue.extend(waiting[side][p])
            tail = p
        return tail

    while queue:
        state = queue.popleft()
        l, r = state
        k = l[0] if l else 0
        if not r:
            lp, rp, drop = (), ((k + 3, 3),), False
        else:
            z, o = r[0]
            if z == 2 and o == 1 and (len(r) == 1 or r[1][0] >= 2):
                lp, rp, drop = (0, k + 2), (), False
            elif (z == 2 and o >= 2) or (z == 3 and o >= 3):
                lp = (k + 2,) if z == 2 else (1, k + 2)
                if o > z:
                    rp, drop = ((2, o - z),), False
                elif len(r) == 1:
                    rp, drop = (), False
                else:
                    a, b = r[1]
                    rp, drop = ((a + 2, b),), True
            elif z in (4, 5):
                lp, rp, drop = (), ((k + 3, o + z - 2),), False
            elif z >= 6:
                lp, rp, drop = (), ((k + 3, 3), (z - 5, o)), False
            else:
                raise ValueError(f'unsafe abstract state: {state}')
        for lt, rt in product(pop(0, l, state), pop(1, r, state)):
            # The checker quantifies over both pops even if the second is unused.
            for rtt in pop(1, rt, state):
                add(push(0, lp, lt), push(1, rp, rtt if drop else rt))
    return sorted(states), [sorted((a, b) for a, bs in e.items() for b in bs) for e in edges]


def lean_list(xs):
    return '[' + ','.join(lean_val(x) for x in xs) + ']'


def lean_val(x):
    if isinstance(x, int):
        return str(x)
    return '(' + ','.join(map(str, x)) + ')'


def emit(states, edges):
    for title, rows in [('states', states), ('leftEdges', edges[0]), ('rightEdges', edges[1])]:
        print(title, len(rows))
        print('\n'.join(f'  ({lean_list(a)},{lean_list(b)}),' for a, b in rows))


if __name__ == '__main__':
    states, edges = close()
    assert (len(states), *map(len, edges)) == (242, 42, 121)
    emit(states, edges)
