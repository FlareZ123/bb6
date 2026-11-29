"""Least reachable subcertificate for a fixed certified push selection.

Untrusted discovery/optimization; the original TwoSidedAutomata.check
remains the proof gate.
"""
from collections import defaultdict
from far_compress import valid, compress


def trim(row, cert):
    """Close the blank start under just the inverse edges needed by live pushes."""
    if not valid(row, cert):
        raise ValueError('invalid input certificate')
    old_pushes = cert['pushes']
    edges = [defaultdict(set), defaultdict(set)]
    wait = [defaultdict(list), defaultdict(list)]
    selected = [{}, {}]
    for d in (0, 1):
        edges[d][0].add((0, 0))
    seen = {(0, 0, 0, 0)}
    todo = [(0, 0, 0, 0)]

    def add(x):
        if x not in seen:
            seen.add(x)
            todo.append(x)

    def pop(d, nxt, j, edge):
        b, pre = edge
        add((nxt, b, j, pre) if d == 0 else (nxt, b, pre, j))

    for q, a, l, r in todo:
        m = row[2*q+a] - 1
        d, w, nxt = int(not (m & 1)), (m >> 1) & 1, m >> 2
        i, z = (l, r)[d], (r, l)[d]
        j = old_pushes[d][i][w]
        selected[d][i, w] = j
        e = (w, i)
        if e not in edges[d][j]:
            edges[d][j].add(e)
            for nxt0, j0 in wait[d][j]:
                pop(1-d, nxt0, j0, e)
        wait[1-d][z].append((nxt, j))
        for e0 in edges[1-d][z]:
            pop(d, nxt, j, e0)

    # Include all states occurring in a reachable triple or selected edge.
    # Retain the blank index zero and remap densely.
    used = [{0}, {0}]
    for _, _, l, r in seen:
        used[0].add(l)
        used[1].add(r)
    for d in (0, 1):
        for j, es in edges[d].items():
            if es:
                used[d].add(j)
                used[d].update(i for _, i in es)
    ids = [{x: i for i, x in enumerate(sorted(u))} for u in used]
    result = dict(
        edges=[[sorted((b, ids[d][i]) for b, i in edges[d][j])
                for j in sorted(used[d])] for d in (0, 1)],
        pushes=[[[ids[d][selected[d][i, w]] if (i, w) in selected[d] else 0
                  for w in (0, 1)] for i in sorted(used[d])] for d in (0, 1)],
        seen=sorted((q, a, ids[0][l], ids[1][r]) for q, a, l, r in seen),
    )
    if not valid(row, result):
        raise ValueError('invalid trimmed certificate')
    return result


def minimize(row, cert, render):
    """Alternate quotient and trimming; retain strict emitted-byte improvements."""
    best = cert
    cost = lambda c: len(render(c).encode('utf-8'))
    best_cost = cost(best)
    while True:
        quotient = compress(row, best)
        trimmed = trim(row, quotient)
        candidate = min((quotient, trimmed), key=cost)
        size = cost(candidate)
        if size >= best_cost:
            return best
        best, best_cost = candidate, size
