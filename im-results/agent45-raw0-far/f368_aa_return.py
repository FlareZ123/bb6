"""Exact finite extremum for the F368 AA clean-precursor hazard cylinders.
See F368-AA-return-algebra.md for the proof reducing the unbounded problem.
No simulation of the original blank-root orbit is performed here.
"""

K = 4666


def mask(n):
    return (1 << n) - 1


def degree(p):
    return p.bit_length() - 1


def div_one_plus(p, s, n):
    """p/(1+t**s) in F2[t]/t**n, via Frobenius doubling."""
    p &= mask(n)
    while s < n:
        p = (p ^ (p << s)) & mask(n)
        s *= 2
    return p


def div_d(p, n):
    """Divide by 1+t+t**2 modulo t**n."""
    q = div_one_plus(p, 3, n)
    return (q ^ (q << 1)) & mask(n)


def multiply_X(p, k):
    """Multiply by (1+z)**k in F2[z]."""
    s = 1
    while k:
        if k & 1:
            p ^= p << s
        k >>= 1
        s *= 2
    return p


def div_X(p):
    """Exact quotient by 1+z when p has even parity."""
    assert p.bit_count() % 2 == 0
    q, j = p >> 1, 1
    while j < p.bit_length():
        q ^= q >> j
        j *= 2
    return q


def v_X(p):
    assert p != 0
    v = 0
    while p.bit_count() % 2 == 0:
        p = div_X(p)
        v += 1
    return v


def x_adic_minima(k):
    """In X coordinates, enumerate the least-degree residue of each cylinder."""
    q = 1  # (1+X)^(-2j) mod X^(k+1)
    best = None
    minimizers = []
    for j in range(k + 3):
        n = j + k + 1
        w = (q ^ (1 << k)) << j
        p = div_d(1 ^ w, n)
        d = degree(p)
        if best is None or d < best:
            best, minimizers = d, [j]
        elif d == best:
            minimizers.append(j)
        q = div_one_plus(q, 2, k + 1)
    return best, minimizers


def z_adic_minima(k):
    """Independent z-adic inverse test: Q=X^k H, with odd H."""
    n = 2 * (k + 2)
    h = div_d(1, n)
    s, b = 1, k
    while b:
        if b & 1:
            h = div_one_plus(h, s, n)
        s *= 2
        b >>= 1
    best = None
    minimizers = []
    for j in range(k + 3):
        r = h & mask(2 * j)
        H = r if r.bit_count() & 1 else r ^ (1 << (2 * j))
        d = k + degree(H) - j
        if best is None or d < best:
            best, minimizers = d, [(j, H)]
        elif d == best:
            minimizers.append((j, H))
    return best, minimizers


def check_witness(k, j, H):
    """Build actual polynomial ancestors and check each clean phase."""
    assert H.bit_count() & 1
    target = multiply_X(H, k)
    assert v_X(target) == k
    p = target
    reverse = [(degree(p), v_X(p))]
    for _ in range(j):
        n = p ^ (p << 1) ^ 1
        assert n & 3 == 0
        p = n >> 2
        assert p.bit_count() & 1
        reverse.append((degree(p), v_X(p)))
    start = p
    for _ in range(j):
        assert p.bit_count() & 1
        p = div_X((p << 2) ^ 1)
    assert p == target
    return start, reverse


def main():
    x_min, x_js = x_adic_minima(K)
    z_min, z_js = z_adic_minima(K)
    assert (x_min, x_js) == (z_min, [j for j, _ in z_js])
    assert (z_min, z_js) == (4665, [(3, 7)])
    p, reverse = check_witness(K, *z_js[0])
    assert degree(p) == z_min
    print("X-adic minimum:", x_min, x_js)
    print("z-adic minimum:", z_min, z_js)
    print("reverse (degree, X-valuation):", reverse)


if __name__ == "__main__":
    main()
