"""Exact shortest unrestricted AA hazard; F368-short-hazard.md.

No simulation of the authentic blank-root orbit is claimed.
Run: python f368_short_hazard.py
"""
from collections import defaultdict
from functools import lru_cache
from f368_grammar import TOK, physical, raw

P0 = int("e119800780000000e11980078000000000000000000000000000000000000000e119800780000000e1", 16)
R0 = int("981fe018181fe018181fe018181fe018181fe018181fe018181fe018181fe018181fe018181fe01818", 16)
PATH = "1110" + "1"*15 + "0" + "1"*307 + "0"


def add4(w):
    t = w.lstrip("U")
    n = len(w)-len(t)
    assert t and t[0] in "VBb"
    if t[0] == "V": return "U"*(n+1)+"B"+t[1:]
    if t[0] == "B": return "U"*(n+2)+"b"+t[1:]
    return "U"*(n+1)+"V"+t[1:]


def pref(s, t):
    return None if t is None else s+t


@lru_cache(maxsize=100000)
def ev(p, w):
    """Output token word or None for halt; D,E,P,M = 0,1,2,3."""
    if w is None: return None
    i, q, out = 0, p, []
    if p in (0, 2):
        pending = p == 2
        while i < len(w) and w[i] in "UV":
            if w[i] == "U":
                out.append("U" if pending else "V")
            elif pending:
                out.append("UV")
                pending = False
            else:
                pending = True
            i += 1
        q = 2 if pending else 0
        out = "".join(out)
    else:
        while i < len(w) and w[i] in "UV": i += 1
        out = "V"*i
    x, r = (w[i], w[i+1:]) if i < len(w) else ("Z", "")
    if q == 0:
        if x == "Z": z = "V"
        elif x == "B": z = pref("V", ev(1, r))
        elif x == "C": z = "U"+r
        else: assert x == "b"; z = "C"+r
    elif q == 2:
        if x == "Z": z = "UB"
        elif x == "B": z = pref("UB", ev(0, r))
        elif x == "b": z = pref("Ub", ev(0, r))
        else:
            assert x == "C"
            g = ev(0, ev(1, r))
            z = None if g is None else add4(g)
    elif q == 1:
        if x == "Z": z = "V"
        elif x == "B": z = "VC"+r
        elif x == "C": z = ev(3, r)
        else: assert x == "b"; z = ev(2, r)
    else:
        if x == "Z": z = "VVC"
        elif x == "B": z = pref("V", ev(1, ev(2, r)))
        elif x == "b": z = pref("V", ev(1, ev(1, r)))
        else: assert x == "C"; z = None
    return pref(out, z)


def split(w):
    if w is None: return None
    s = w.lstrip("UV")
    return w[:len(w)-len(s)], s


def shortest():
    layer, seen = [""], {""}
    ways, parent = {"": 1}, {}
    for depth in range(328):
        nxt, nw, hits = [], defaultdict(int), []
        for w in layer:
            for p in (0, 1):
                z = split(ev(2 if p else 0, w))
                if z is None:
                    hits.append((w, p, ways[w]))
                    continue
                s = z[1]
                if s in seen: continue
                if s not in nw:
                    nxt.append(s)
                    parent[s] = w, p
                nw[s] += ways[w]
        if hits:
            assert depth == 327 and len(seen) == 54580, (depth, len(seen))
            assert len(hits) == 1 and hits[0][2] == 1, hits
            w, p, _ = hits[0]
            assert len(w) == 302 and w.translate(str.maketrans("", "", "UV")) == "BCC"
            path = str(p)
            while w:
                w, p = parent[w]
                path = str(p)+path
            assert path == PATH
            print("shortest", len(path), "states", len(seen), "unique")
            return path
        seen.update(nxt)
        layer, ways = nxt, nw
    raise AssertionError("hazard not found")


def div_x(x):
    assert x.bit_count() % 2 == 0
    y, j = x >> 1, 1
    while j < x.bit_length():
        y ^= y >> j
        j *= 2
    return y


def realize(path):
    P = z = E = 0
    Xpow, s, flips = 1, "", 0
    for j, bit in enumerate(path):
        p = int(bit)
        if 1-z.bit_count()%2 != p:
            P ^= Xpow
            z ^= 1 << E
            flips += 1
        assert 1-z.bit_count()%2 == p
        out = split(ev(2 if p else 0, s))
        if out is None:
            assert j == len(path)-1
            break
        v, s = out
        m = len(v)
        code = int(v.replace("U","0").replace("V","1"), 2) if v else 0
        z = (div_x(z if p else (z << 1)^1) << m)^code
        E += m+1-p
        Xpow ^= Xpow << 1
    assert P == P0 and flips == 123 and P.bit_length()-1 == 327
    return P


def change_basis(x):
    y, p = 0, 1
    while x:
        if x & 1: y ^= p
        x >>= 1
        p ^= p << 1
    return y


def inv1p(x, step, n):
    mask = (1 << n)-1
    while step < n:
        x = (x ^ (x << step)) & mask
        step *= 2
    return x & mask


def clean_preimage_minimum():
    assert change_basis(P0) == R0 and change_basis(R0) == P0
    n = 328
    F = (1 ^ R0 ^ (R0 << 1) ^ (R0 << 2)) & ((1 << n)-1)
    best, js = n+1000, []
    for j in range(330):
        N = n+j
        x = (1 ^ (F << j)) & ((1 << N)-1)
        x = inv1p(x ^ (x << 1), 3, N)
        deg = x.bit_length()-1
        if deg < best: best, js = deg, []
        if deg == best: js.append(j)
        F = inv1p(F, 2, n)
    assert (best, js) == (327, [0])
    print("clean precursor minimum", best, js)


def replay(P, path):
    left = physical("".join("V" if x=="1" else "U" for x in bin(P)[3:]))
    l, ticks = left, 0
    for j, bit in enumerate(path):
        i, p = 0, 0
        while l[i:i+6] in (TOK["U"], TOK["V"]):
            p ^= int(l[i:i+6] == TOK["V"])
            i += 6
        assert p == int(bit)
        status, n, out = raw(l, limit=10000000)
        ticks += 4+n
        if status == "halt":
            assert j == len(path)-1
            break
        assert status == "ok"
        l = out
    assert ticks == 5506252

    # Original six-state table, no use of macro transitions.
    table = (((1,1,1),(0,1,2)), ((0,-1,0),(0,1,0)),
             ((0,-1,3),(0,1,0)), ((1,-1,4),None),
             ((0,-1,5),(1,-1,1)), ((1,-1,0),(1,-1,3)))
    tape = {-j-1 for j, b in enumerate(left) if b=="1"}
    head = q = ordinary = 0
    while ordinary <= ticks:
        tr = table[q][int(head in tape)]
        if tr is None: break
        v, direction, q = tr
        if v: tape.add(head)
        else: tape.discard(head)
        head += direction
        ordinary += 1
    assert (ordinary, head, q, head in tape) == (5506251, -3483, 3, True)
    assert ordinary+1 == ticks
    print("original ordinary ticks", ordinary, "head", head, "D1")


if __name__ == "__main__":
    path = shortest()
    P = realize(path)
    clean_preimage_minimum()
    replay(P, path)
