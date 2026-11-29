#!/usr/bin/env python3
"""Independent finite crossing-history certificate checker.
No sampled trajectory or discovery heuristic is trusted.
See CrossingFrontier.md for the local-to-global execution proof.
"""
import base64
import gzip
import json
import sys
from collections import defaultdict, deque
from pathlib import Path

TABLES = {
    73: '1RB1RE_1RC0LB_0RD0RA_1LD1LB_---1RF_0RC1RB',
    76: '1RB1RE_1RC0LB_0RD0RA_1LD1LB_---1RF_1RC0RB',
    163: '1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1LF_0RA1RA',
    194: '1RB0RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1RD1RB',
}
START = (1, 1)
EMPTY = ()

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def parse_machine(s):
    rows = s.replace('_', '')
    require(len(rows) == 36, 'table length')
    return [None if (r := rows[i:i+3]) == '---' else
            (int(r[0]), 1 if r[1] == 'R' else -1, ord(r[2])-65)
            for i in range(0, 36, 3)]

def entry(machine, steps, word):
    tape = set()
    head = state = 0
    for _ in range(steps):
        move = machine[2*state + (head in tape)]
        require(move is not None, 'undefined entry move')
        bit, direction, state = move
        if bit: tape.add(head)
        else: tape.discard(head)
        head += direction
    require(state == 1 and tape == {head+i for i, b in enumerate(word) if b},
            'incorrect blank-start entry')
    return head

def check_local(machine, left, x, y, right):
    require(x in (0, 1) and y in (0, 1), 'invalid bit')
    require(all(0 <= q < 6 for q in left + right), 'invalid state')
    require(len(left) % 2 == len(right) % 2 == 0, 'odd boundary history')
    if not left:
        require(not right and x == y, 'unvisited cell changed')
        return 0
    l, r = 1, 0
    state, bit = left[0], x
    visits = 0
    while True:
        move = machine[2*state + bit]
        require(move is not None, 'undefined local move')
        bit, direction, state = move
        visits += 1
        if direction == -1:
            require(l < len(left) and left[l] == state, 'left exit mismatch')
            l += 1
            if l == len(left):
                require(r == len(right) and bit == y, 'local final mismatch')
                return visits
            state = left[l]
            l += 1
        else:
            require(r+1 < len(right) and right[r] == state, 'right exit mismatch')
            state = right[r+1]
            r += 2

def read_dfa(raw):
    rows, accepting = raw
    n = len(rows)
    require(n > 0 and all(len(r) == 2 and all(-1 <= j < n for j in r) for r in rows), 'bad DFA')
    A = frozenset(accepting)
    require(all(0 <= a < n for a in A), 'bad acceptance state')
    require(all(rows[a][0] in A for a in A), 'not closed under zero padding')
    return rows, A

def step(dfa, q, b):
    return dfa[0][q][b] if q >= 0 else -1

def accepts(dfa, word):
    q = 0
    for b in word: q = step(dfa, q, b)
    return q in dfa[1]

def relation(machine, raw):
    edges = defaultdict(list)
    pred0 = defaultdict(set)
    visits = 0
    for l, x, y, r in raw:
        l, r = tuple(l), tuple(r)
        visits += check_local(machine, l, x, y, r)
        edges[l].append((x, y, r))
        if x == 0: pred0[r].add(l)
    finals = {EMPTY}
    todo = deque(finals)
    while todo:
        for l in pred0[todo.popleft()]:
            if l not in finals:
                finals.add(l)
                todo.append(l)
    return edges, finals, visits

def domain(dfa, edges, finals):
    start = (0, frozenset([START]))
    seen = {start}
    todo = deque([start])
    while todo:
        q, states = todo.popleft()
        if q in dfa[1]:
            require(bool(states & finals), 'domain inclusion fails')
        for b in (0, 1):
            u = step(dfa, q, b)
            if u < 0: continue
            v = frozenset(r for h in states for x, _, r in edges[h] if x == b)
            z = (u, v)
            if z not in seen: seen.add(z); todo.append(z)
    return len(seen)

def image(dfa, nxt, edges):
    start = (0, step(nxt, 0, 0), START)
    seen = {start}
    todo = deque([start])
    while todo:
        q, o, h = todo.popleft()
        if q in dfa[1] and h == EMPTY:
            require(o in nxt[1], 'image inclusion fails')
        for x, y, r in edges[h]:
            u = step(dfa, q, x)
            if u < 0: continue
            z = (u, step(nxt, o, y), r)
            if z not in seen: seen.add(z); todo.append(z)
    return len(seen)

def verify(cert):
    id = cert['id']
    require(cert['table'] == TABLES[id], 'literal mismatch')
    machine = parse_machine(cert['table'])
    L = [read_dfa(raw) for raw in cert['languages']]
    P = cert['period']
    require(P == len(L) == len(cert['edges']) and P > 0, 'period mismatch')
    steps, word = cert['roots'][0]
    require(all(b in (0, 1) for b in word), 'bad root word')
    head = entry(machine, steps, word)
    require(accepts(L[0], word), 'root not in phase 0')
    print(f'Leaf {id}: exact blank entry {steps} steps, B at {head}, word {"".join(map(str,word))}')
    for i, raw in enumerate(cert['edges']):
        edges, finals, visits = relation(machine, raw)
        n = domain(L[i], edges, finals)
        m = image(L[i], L[(i+1) % P], edges)
        print(f'  phase {i}: DFA {len(L[i][0])}, local rows {len(raw)}, local visits {visits}, domain product {n}, image product {m}')
    print(f'PASS {id}: all finite obligations for the crossing-history induction')

if __name__ == '__main__':
    for path in sys.argv[1:]:
        data = Path(path).read_bytes()
        if path.endswith('.gz.b64'):
            data = gzip.decompress(base64.b64decode(data))
        verify(json.loads(data))
