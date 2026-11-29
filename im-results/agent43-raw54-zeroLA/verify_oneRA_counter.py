#!/usr/bin/env python3
"""Finite checks for the Raw54 E1=0LA / E0=1RA counter hypothesis.

This is a research verifier, not a proof. It uses the same move ordering as
im-results/agent24-raw45/generate_depth2_covers.py:
    for write in (0,1), for right in (0,1), for next_state in A..F.
"""
from functools import lru_cache

MOVES = [(w, r, q) for w in (0, 1) for r in (0, 1) for q in range(6)]
TAGS = [f'{w}{"R" if r else "L"}{chr(65+q)}' for w, r, q in MOVES]
TABLES = {
    "A": "1RB0LA_1RC0RE_0RD0RF_1LD0LE_1RA0LA_---1RA",
    "B": "1RB0LA_1RC0RE_0RD1RF_1LD0LE_1RA0LA_---0LB",
}

def parse(s):
    s = s.replace("_", "")
    assert len(s) == 36
    return tuple(-1 if s[i:i+3] == "---" else TAGS.index(s[i:i+3])
                 for i in range(0, 36, 3))

def rawstep(p, c):
    q, left, right = c
    symbol = int(left[:1] or "0")
    m = p[2*q + symbol]
    if m < 0:
        raise RuntimeError(f"F0 hole at q={q}, left={left!r}, right={right!r}")
    w, move_right, q2 = MOVES[m]
    w = str(w)
    if move_right:
        return q2, (right[:1] or "0") + w + left[1:], right[1:]
    return q2, left[1:], w + right

def run(p, c, steps):
    for _ in range(steps):
        c = rawstep(p, c)
    return c

def add_first(xs, d):
    return (xs[0] + d,) + xs[1:] if xs else ()

def dec_first(xs):
    assert not xs or xs[0] > 0
    return (xs[0] - 1,) + xs[1:] if xs else ()

@lru_cache(None)
def E(n):
    if n == 0:
        return ()
    q, r = divmod(n, 4)
    tail = E(q)
    if r == 0:
        return add_first(tail, 6)
    if r == 1:
        return (1,) + add_first(tail, 3)
    if r == 2:
        return (3, 0) + dec_first(tail)
    return (1, 0, 0) + dec_first(tail)

@lru_cache(None)
def RA(n):
    q, r = divmod(n, 4)
    return 0 if r in (0, 2) else 14 if r == 1 else 20 + RA(q)

@lru_cache(None)
def RB(n):
    q, r = divmod(n, 4)
    return 0 if r in (0, 2) else 16 if r == 1 else 22 + RB(q)

def gap_word(gaps):
    return "".join("0"*g + "11" for g in gaps)

def cfg(gaps):
    # The current cell is the first zero in the encoded word. In the O
    # representation, an empty left list means that current cell is blank.
    word = gap_word(gaps)
    assert word.startswith("0")
    return (0, "", word[1:])

def P(n):
    return cfg((3, 3) + (2,)*n + (0,) + E(n))

def I(n):
    return cfg((7,) + (2,)*n + add_first(E(n+1), 4))

def Q(n):
    return cfg((3, 3) + (2,)*n + add_first(E(n+1), 4))

def J(n):
    return cfg((7,) + (2,)*(n+1) + (0,) + E(n+1))

def D(n):
    # rawstep's left string includes the current cell; the Lean O.l stack
    # starts immediately to its left. At this boundary the current cell is 1.
    left = "1" + "0" + "1"*5 + "0" + "1110"*n + "1"*4
    return (3, left, gap_word(E(n)))

def C(n):
    # Common B0 carry-output boundary, for n >= 1.
    left = "0" + "1"*4 + "0111"*(n-1) + "1"
    right = gap_word((4,) + add_first(E(n+1), 4))
    return (1, left, right)

def verify(limit=50):
    parsed = {name: parse(table) for name, table in TABLES.items()}
    for name, p in parsed.items():
        assert run(p, (0, "", ""), 41) == P(0), (name, "seed")
        for n in range(limit):
            if name == "A":
                pi = 14*n + 43 + RA(n)
                qi = 14*n + 48
            else:
                pi = 16*n + 45 + RB(n)
                qi = 16*n + 50
            if n == 0:
                assert run(p, P(n), pi) == I(n), (name, n, "P->I base")
            else:
                prefix = 4*n + 17 if name == "A" else 6*n + 19
                carry = 26 + (RA(n) if name == "A" else RB(n))
                assert run(p, P(n), prefix) == D(n), (name, n, "P->D")
                assert run(p, D(n), carry) == C(n), (name, n, "D->C")
                assert run(p, C(n), 10*n) == I(n), (name, n, "C->I")
            assert run(p, I(n), 7) == Q(n), (name, n, "I->Q")
            qj = 14*n + 41 if name == "A" else 16*n + 43
            assert run(p, Q(n), qj) == J(n), (name, n, "Q->J")
            assert run(p, J(n), 7) == P(n+1), (name, n, "J->P")
            assert qj + 7 == qi
        print(f"{name}: seed and all three macros verified for n < {limit}")
    print("All checks are finite computational evidence, not a proof.")

if __name__ == "__main__":
    verify()
