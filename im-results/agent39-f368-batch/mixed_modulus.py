"""Construct fatal F368 prepared codes in arbitrary polynomial congruence classes.

Run python mixed_modulus.py [--reset-audit] in this directory.
Bit polynomials use F2, not integer arithmetic. Uses the existing grammar.
"""
import argparse
from collections import Counter
from itertools import product
from functools import lru_cache
from batched import basis, mul_z, one_x, direct
from excursions import closure, next_s

HAZARD = int(
    "e119800780000000e11980078000000000000000000000000000000000000000e119800780000000e1",
    16,
)


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def rem(a, m):
    assert m > 0
    while a.bit_length() >= m.bit_length():
        a ^= m << (a.bit_length() - m.bit_length())
    return a


def weight(s):
    return s.count("B") + s.count("C") + 2 * s.count("b")


def hazard_word():
    p, s = basis(HAZARD), ""
    out = []
    for j in range(328):
        out.append(1 - (p & 1))
        q = one_x(p, s)
        if q is None:
            assert j == 327
            return out
        p, s, _ = q
    raise AssertionError("known fatal word did not fail")


def witness(A, M, s="", top=1, degree=None):
    """Return (Q, failure decision, v_X(M), combined modulus degree).

    A,M,Q,top are z-coordinate integer codes. The top pattern includes the
    monic sentinel. degree=None chooses the least allowed degree for the
    constructed CRT cylinder (not the global minimum over fatal cylinders).
    """
    assert M > 0 and top > 0
    A = rem(A, M)
    ax, mx = basis(A), basis(M)
    v = (mx & -mx).bit_length() - 1
    R, P, t, E, N, failed = ax, ax, s, 0, 0, False

    def take(p):
        nonlocal R, P, t, E, N, failed
        assert not failed
        if p != 1 - (P & 1):
            # Initial X^N perturbation transports to z^E at current step.
            R ^= 1 << N
            P ^= mul_z(1, E)
        assert p == 1 - (P & 1)
        q = one_x(P, t)
        N += 1
        if q is None:
            failed = True
        else:
            P, t, e = q
            E += e

    for _ in range(v):
        take(1 - (P & 1))
        if failed:
            break
    if not failed:
        w = weight(t)
        for _ in range(w):
            if not t or failed:
                break
            take(0)
        assert failed or not t
        if not failed:
            for p in hazard_word():
                take(p)
                if failed:
                    break
    assert failed
    fail = N
    assert fail <= v + weight(s) + (v + 1)//2 + 328
    N = max(N, v)
    assert (R ^ ax) & ((1 << v) - 1) == 0

    # In X-coordinates M = X^v U, U odd. Solve U H = (R+A)/X^v
    # modulo X^(N-v), coefficient by coefficient.
    k = N - v
    mask = (1 << k) - 1
    delta, U, H = ((R ^ ax) >> v) & mask, mx >> v, 0
    for i in range(k):
        if (delta >> i) & 1:
            H ^= 1 << i
            delta ^= U << i
    assert delta & mask == 0
    base = basis(ax ^ mul(mx, H))
    L = basis(mx << k)
    ell = L.bit_length() - 1
    h = top.bit_length()
    d = ell + h - 1 if degree is None else degree
    if d < ell + h - 1:
        raise ValueError("requested degree below this witness's CRT cutoff")
    T = top << (d - h + 1)
    Q = T ^ rem(base ^ T, L)
    assert Q.bit_length() == d + 1
    assert Q >> (d - h + 1) == top
    assert rem(Q, M) == A
    assert (basis(Q) ^ R) & ((1 << N) - 1) == 0
    _, _, _, successful = direct(basis(Q), s, N)
    assert successful + 1 == fail
    return Q, fail, v, ell


def reset_audit():
    S, pairs, path, _, edges = closure(302)
    assert path is None and len(S) == 457
    A = {s for s, _ in pairs}
    assert len(A) == 100010

    @lru_cache(maxsize=None)
    def clean_distance(s):
        if not s:
            return 0
        t = next_s(s, 0)
        assert t is not None and weight(t) < weight(s)
        return 1 + clean_distance(t)

    a = Counter(clean_distance(s) for s in A)
    b = Counter(clean_distance(s) for s in S)
    assert a == {0:1,1:39740,2:47044,3:11714,4:1441,5:69,6:1}
    assert b == {0:1,1:152,2:199,3:90,4:14,5:1}

    def shortest(s):
        if not s:
            return 0
        for n in range(1, 5):
            for bits in product((0, 1), repeat=n-1):
                t = s
                for p in (*bits, 0):
                    t = next_s(t, p)
                    if t is None:
                        break
                if t == "":
                    return n
        raise AssertionError(("missing short reset", s))

    c = Counter(shortest(s) for s in S)
    assert max(c) == 4 and c[4] == 13
    print("clean-only distances", sorted(b.items()), sorted(a.items()))
    print("shortest clean-boundary resets", sorted(c.items()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reset-audit", action="store_true")
    args = ap.parse_args()
    count = maximum = 0
    for v, u, s in product(
        (0,1,2,5,13,32,64,127),
        (1,3,7,0x15,0x293),
        ("","B","C","b","BUVC","CBC","bUBB"),
    ):
        M = basis(u << v)
        A = rem(count*31+1, M)
        Q, n, vv, ell = witness(A, M, s, top=0x2d)
        assert vv == v
        count += 1
        maximum = max(maximum, n)
    assert (count, maximum) == (280,457)
    print("mixed-modulus witness cases", count, "max failure decision", maximum)
    if args.reset_audit:
        reset_audit()


if __name__ == "__main__":
    main()

