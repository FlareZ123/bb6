"""Exact finite F368 return search, accelerated by X-adic dyadic truncation.
The source macro rules are F368Macro.lean; the polynomial perturbation
identity is F368PolyDynamics.lean. This executable is computational
evidence, not a kernel certificate of an unbounded orbit.

Usage: python f368_dyadic.py 20
       python f368_dyadic.py --witness
       python f368_dyadic.py --test
"""
from collections import Counter
from functools import lru_cache
from time import monotonic

U, V = "010101", "010001"
AA, B, C = "0101", "01010001", "01011"

def split(l):
    w = []
    while l[:6] in (U, V):
        w.append(int(l[:6] == V))
        l = l[6:]
    return tuple(w), l.rstrip("0")

def ret(l, phase=0, limit=1000000):
    """D-to-A return with arbitrary untouched right tail.
    Abort if an A read would cross that tail, or D1 is read."""
    l = (V if phase else "") + l
    r, q, n = "", "D", 0
    for _ in range(limit):
        if q == "D":
            a, b, c = (l + "000")[:3]
            if a == "0" and b == "1":
                if c == "1":
                    return "halt", n + 4, l, r
                l, r, n = l[3:], "101" + r, n + 3
            elif a == "1" and b == "0":
                l, r, n = l[3:], "011" + r, n + (5 if c == "1" else 7)
            elif a == "0" and b == "0":
                l, q, n = "010" + str(1 - int(c)) + l[3:], "A", n + 7
            else:
                l, q, n = "000" + l[2:], "A", n + 5
        else:
            if not r:
                return "ok", n, l.rstrip("0")
            if len(r) < 2:
                return "odd", n, l, r
            a, b = r[:2]
            if b == "1":
                l, r, n = "0" + str(1 - int(a)) + l, r[2:], n + 2
            else:
                r, q, n = "0" + r[2:], "D", n + (2 if a == "1" else 4)
        l = l.rstrip("0")
    return "limit", n, l, r

def divX(P):
    """Quotient by 1+z in F2[z], using doubling prefix XOR."""
    n, x, j = P.bit_length(), P >> 1, 1
    while j < n:
        x ^= x >> j
        j *= 2
    return x

def scanP(P):
    p = 1 - (P.bit_count() & 1)
    q = divX(P)
    return p, q if p else q ^ P

def vcode(w):
    x = 0
    for b in w:
        x = (x << 1) | b
    return x

@lru_cache(maxsize=None)
def suffix_rule(s, p):
    r = ret(s, p)
    if r[0] != "ok":
        return None, r
    v, t = split(r[2])
    return (len(v), vcode(v), t), r

def xpow(H, k):
    """Multiply by X^k, X=1+z, using Frobenius."""
    shift = 1
    while k:
        if k & 1:
            H ^= H << shift
        shift *= 2
        k >>= 1
    return H

def divmod_dyadic(P, n):
    """Exact quotient and residue by X^n=1+z^n, n a power of two."""
    assert n > 0 and n & (n - 1) == 0
    q, j = P >> n, n
    while j < P.bit_length():
        q ^= q >> j
        j *= 2
    r = P ^ q ^ (q << n)
    assert r.bit_length() <= n
    return q, r

class Search:
    def __init__(self, threshold=128, verbose=0):
        self.threshold, self.verbose = threshold, verbose
        self.steps = self.streak = self.maxstreak = self.maxs = self.hash = 0
        self.failure, self.start = None, monotonic()

    def small(self, P, s, n):
        E = 0
        for j in range(n):
            p, Q = scanP(P)
            rule, raw = suffix_rule(s, p)
            if rule is None:
                self.failure = (self.steps, p, s, raw)
                return P, s, E, j
            m, v, t = rule
            P, s, E = (Q << m) ^ v, t, E + m + (1 - p)
            self.steps += 1
            self.streak = self.streak + 1 if p else 0
            self.maxstreak = max(self.maxstreak, self.streak)
            self.maxs = max(self.maxs, len(s))
            self.hash = (self.hash * 65599 + p + 1) & ((1 << 64) - 1)
            if self.verbose and self.steps % self.verbose == 0:
                print("steps", self.steps, "maxstreak", self.maxstreak,
                      "maxsuffix", self.maxs, "cache", suffix_rule.cache_info().currsize,
                      "seconds", round(monotonic() - self.start, 2), flush=True)
        return P, s, E, n

    def advance(self, P, s, n):
        """For P=R+X^n H, run R for n steps; restore z^E H.
        A partial failure after k steps restores z^E X^(n-k) H."""
        H, R = divmod_dyadic(P, n)
        if n <= self.threshold:
            Q, t, E, k = self.small(R, s, n)
        else:
            Q, t, E, k = self.advance(R, s, n // 2)
            if k == n // 2:
                Q, t, F, j = self.advance(Q, t, n // 2)
                E, k = E + F, k + j
        return Q ^ (xpow(H, n - k) << E), t, E, k

def test():
    import random
    rng = random.Random(7368)
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        for _ in range(10):
            P, s = rng.getrandbits(2 * n + 3), AA
            S, T = Search(8), Search(n)
            assert S.advance(P, s, n) == T.small(P, s, n)
            assert S.hash == T.hash
    print("dyadic vs direct: 110 seeded comparisons passed")

def witness():
    """Exact prepared-state obstruction, independently replayable by C++."""
    P, s = 1, ""
    for n in range(4666):
        p, Q = scanP(P)
        rule, raw = suffix_rule(s, p)
        assert rule is not None, raw
        m, v, s = rule
        P = (Q << m) ^ v
    assert s == C + V * 6 + C + AA
    assert P.bit_length() - 1 == 4479
    w = "".join(V if b == "1" else U for b in bin(P)[3:])
    outer = B + w + s
    bad = ret(outer, 0)
    assert bad[:2] == ("halt", 40449), bad
    print("blank 4666 returns: blocks", len(w)//6, "suffix", s)
    print("wrapped clean suffix: length", len(outer), "fatal ticks", bad[1])
    print("Prepared polynomial (1+z)^4666, suffix AA, enters this wrapper")
    print("after 4666 pending-phase returns, then the fatal clean phase.")

if __name__ == "__main__":
    import sys
    arg = sys.argv[1] if len(sys.argv) > 1 else "20"
    if arg == "--test":
        test()
    elif arg == "--witness":
        witness()
    else:
        test()
        S = Search(128, 1000000)
        P, s, E, k = S.advance(1, "", 2 ** int(arg))
        print("RESULT", k, "degree", P.bit_length() - 1, "suffix", s,
              "exponent", E, "hash", hex(S.hash), "maxstreak", S.maxstreak,
              "maxs", S.maxs, "failure", S.failure, "seconds", monotonic() - S.start)
