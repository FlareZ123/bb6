"""Deterministic tests of the finite all-pass virgin response lemmas.
No simulation of the authentic orbit; the arithmetic proof is in BoundedPeriods.md.
"""
from itertools import product
import random


def trim(p, m):
    p = list(p)
    while p and p[-1] == m:
        p.pop()
    return tuple(p)


def weight(p, m):
    w = 2-m
    for u in reversed(p):
        w = u-2+2*w
    return w


def lift(p, m):
    """Return trimmed output and parity code, or None if no safe all-pass response."""
    w = weight(p, m)
    if w > 0 or w % 5:
        return None
    e = -w//5
    x = pending = code = 0
    out = []
    for i in range(max(len(p), e.bit_length())+1):
        u = p[i] if i < len(p) else m
        bit = (x+u)%2
        code |= bit << i
        y = (x+u-2+5*bit)//2
        mass = x+u-y
        assert y >= 0 and mass >= 0
        if bit:
            pending += mass
        else:
            if mass < (6 if out else 5):
                return None
            out.append(pending+mass)
            pending = 0
        x = y
    assert code == e and x == m-2 and pending == 0
    return trim(out, m), e


def check(p, m):
    q = p = trim(p, m)
    n = 0
    while True:
        res = lift(q, m)
        if res is None:
            return n
        t, e = res
        n += 1
        assert n <= len(p)+3
        assert len(t)<len(q) or (t and t[-1]>=2*m-5)
        if t and t[-1]>=2*m-5:
            nxt = lift(t,m)
            if nxt is not None:
                assert nxt[1]==0
                assert t in ((2*m-2,), (8,2*m-5))
                assert nxt[0] in ((),(5,))
        if q in ((),(5,)):
            assert lift(t,m) is None
        q=t


def main():
    total=0
    longest=(0,(),0)
    def visit(p,m):
        nonlocal total,longest
        n=check(p,m)
        total+=1
        if n>longest[0]: longest=n,p,m
    for m in range(6,101):
        for p in ((),(5,),(2*m-2,),(8,2*m-5)):
            visit(p,m)
    for m in range(6,26):
        for n in range(1,4):
            for p in product(range(5,15), repeat=n):
                if 5 not in p[1:]: visit(p,m)
    rng=random.Random(8162026)
    for _ in range(100000):
        m=rng.randrange(6,10000)
        n=rng.randrange(0,17)
        p=tuple(rng.randrange(5 if i==0 else 6,3*m) for i in range(n))
        visit(p,m)
    print(f'checked {total} inputs; longest chain = {longest}')


if __name__=='__main__': main()
