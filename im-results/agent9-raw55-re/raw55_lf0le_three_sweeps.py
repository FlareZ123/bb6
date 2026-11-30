#!/usr/bin/env python3
"""Exact finite-word rewrites for three Raw55 cylinders; opaque tails are never read."""
import itertools

CASES = [
    ("ldle", "1RB---1RC---0RD0LD1LD0RE0LA1LF0LE0LE", 2, 4),
    ("ldre", "1RB---1RC---0RD0LD1LD0RE0LA1LF0LE0RE", 4, 6),
    ("lfre", "1RB---1RC---0RD0LF1LD0RE0LA1LF0LE0RE", 4, 6),
]

def step(table, config):
    q, l, r = config
    a = l[0] if l else "0"
    if a not in "01":
        raise ValueError("opaque tail read")
    slot = 2*q + int(a)
    m = table[3*slot:3*slot+3]
    if m == "---":
        raise ValueError("unknown transition")
    q = ord(m[2]) - ord("A")
    if m[1] == "R":
        return (q, (r[0] if r else "0") + m[0] + l[1:], r[1:])
    return (q, l[1:], m[0] + r)

def run(table, n, config):
    for _ in range(n):
        config = step(table, config)
    return config

def fragments(c, d):
    return [
        (11, (0,"",""), (0,"","001011")),
        (10, (0,"0X","001010Y"), (0,"01011X","00Y")),
        (10, (0,"","001010Y"), (0,"01011","00Y")),
        (15, (0,"0X","001011"), (0,"011011X","0")),
        (15, (0,"","001011"), (0,"011011","0")),
        (8, (0,"01X","0"), (4,"11X","011")),
        (c, (4,"11X","Y"), (4,"X","01Y")),
        (d, (4,"1011X","Y"), (4,"X","0101Y")),
        (1, (4,"","Y"), (0,"","0Y")),
    ]

def first_match(table, start, target, cap=120):
    for n in range(cap+1):
        if start == target:
            return n
        try:
            start = step(table, start)
        except ValueError:
            return None
    return None

def main():
    for name, table, c, d in CASES:
        for n, start, target in fragments(c,d):
            assert run(table,n,start) == target, (name,n,start,target)
        for k in range(40):
            t = 10*k+15+8+c+d*(k+1)+1
            assert run(table,t,(0,"","00"+"1010"*k+"1011")) == (0,"","00"+"1010"*(k+1)+"1011")
        print(name, "nine exact chunks and 40 whole-epoch sanity checks pass")
    moves = ["".join(p) for p in itertools.product("01","LR","ABCDEF")]
    found = []
    probes = [
        ((0,"",""),(0,"","001011")),
        ((0,"0X","001010Y"),(0,"01011X","00Y")),
        ((0,"0X","001011"),(0,"011011X","0")),
        ((0,"01X","0"),(4,"11X","011")),
        ((4,"11X","Y"),(4,"X","01Y")),
        ((4,"1011X","Y"),(4,"X","0101Y")),
    ]
    for c,f in itertools.product(moves, repeat=2):
        t = "1RB---1RC---0RD"+c+"1LD0RE0LA1LF0LE"+f
        ns = [first_match(t,a,b) for a,b in probes]
        if None not in ns:
            found.append((t,ns))
    assert {t for t,_ in found} == {t for _,t,_,_ in CASES}
    for t,ns in found:
        print(t,ns)

if __name__ == "__main__":
    main()
