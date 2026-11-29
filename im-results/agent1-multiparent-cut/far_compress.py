"""Untrusted context quotient of a finite two-stack nonhalting certificate.

The original Lean TwoSidedAutomata.check is still the acceptance test.
"""

def valid(row, cert):
    edges, pushes, seen = (cert[k] for k in ('edges', 'pushes', 'seen'))
    sizes = tuple(map(len, edges))
    if min(sizes) == 0 or any(len(pushes[d]) != sizes[d] for d in (0, 1)):
        return False
    if any((0, 0) not in edges[d][0] for d in (0, 1)):
        return False
    states = set(seen)
    if (0, 0, 0, 0) not in states:
        return False
    if any(b not in (0, 1) or not 0 <= i < sizes[d]
           for d in (0, 1) for es in edges[d] for b, i in es):
        return False
    for q, a, l, r in states:
        if not (0 <= q < 6 and a in (0, 1) and 0 <= l < sizes[0] and 0 <= r < sizes[1]):
            return False
        m = row[2*q+a] - 1
        if m < 0:
            return False
        d = int(not (m & 1))
        w, nxt = (m >> 1) & 1, m >> 2
        i, z = (l, r)[d], (r, l)[d]
        j = pushes[d][i][w]
        if not 0 <= j < sizes[d] or (w, i) not in edges[d][j]:
            return False
        for b, pre in edges[1-d][z]:
            successor = (nxt, b, j, pre) if d == 0 else (nxt, b, pre, j)
            if successor not in states:
                return False
    return True


def compress(row, cert):
    """Merge indices with equal complete (control, symbol, other-side) contexts.

    Only actually used push keys are candidates. Keeping every inverse edge
    makes the quotient safe even when the original deterministic pushes are
    not a congruence. The independent check below covers every new triple.
    """
    old_edges, old_pushes, seen = (cert[k] for k in ('edges', 'pushes', 'seen'))
    maps, sizes = [], []
    for d in (0, 1):
        contexts = [set() for _ in old_edges[d]]
        for q, a, l, r in seen:
            contexts[(l, r)[d]].add((q, a, (r, l)[d]))
        classes = {}
        maps.append([classes.setdefault(frozenset(s), len(classes)) for s in contexts])
        sizes.append(len(classes))
    edges = [[set() for _ in range(n)] for n in sizes]
    choices = [{}, {}]
    for d in (0, 1):
        for j, es in enumerate(old_edges[d]):
            edges[d][maps[d][j]].update((b, maps[d][i]) for b, i in es)
    for q, a, l, r in sorted(seen):
        m = row[2*q+a]-1
        d, w = int(not (m & 1)), (m >> 1) & 1
        i = (l, r)[d]
        choices[d].setdefault((maps[d][i], w), maps[d][old_pushes[d][i][w]])
    result = dict(
        edges=[[sorted(es) for es in side] for side in edges],
        pushes=[[[choices[d].get((i, w), 0) for w in (0, 1)]
                 for i in range(sizes[d])] for d in (0, 1)],
        seen=sorted({(q, a, maps[0][l], maps[1][r]) for q, a, l, r in seen}),
    )
    if not valid(row, result):
        raise ValueError('invalid quotient certificate')
    return result
