"""Exact inverse candidate enumeration for a dangerous-family feeder.

This enumerates locally guarded complete epochs with zero or one interior Far,
subject to necessary positive-time source-root parity and the previously proved
Equal exclusion. It does not assert reachability of any returned anchor.
"""
from math import isqrt


def exact_div(n: int, d: int) -> int | None:
    q, rem = divmod(n, d)
    return q if rem == 0 and q >= 0 else None


def trailing_cap(k: int) -> int:
    m = 24*k + 21
    linear = 12*k + 13
    upper_l = 126*k + 300 + 21*linear
    # 2^b <= (92 + 96*upper_l) * 2^(2*floor(m/b)).
    # Above 2*sqrt(m), this forces b <= 2*ceil(log2(92+96*upper_l)).
    return min(linear, max(2*isqrt(m)+2, 2*(92+96*upper_l).bit_length()))


def high(a: int, d: int, h: int) -> tuple[int, int] | None:
    D = ((d+3) << h)-3
    A = a+d+h-D
    return (A, D) if A >= 0 else None


def valid(k: int, r: int, c: int, h: int, b: int | None) -> bool:
    if r % 2 or (c == 2 and r % 4 != 2):
        return False
    state = high(r, c, h)
    if state is None:
        return False
    a, d = state
    if b is not None:
        if d-3*a < 3:  # interior Far cannot itself create a small boundary
            return False
        state = high(4*a+6, d-3*a, b)
        if state is None:
            return False
        a, d = state
    return a < d <= 3*a and (d-a) % 2 == 1 and 7*(4*a+6)+168*k+190 == 1 << (24*k+27)


def candidates(k: int) -> list[tuple[int, int, int, int | None]]:
    if k < 0:
        raise ValueError("k must be nonnegative")
    m = 24*k+21
    P = 1 << m
    out = []

    def add(r: int | None, c: int, h: int, b: int | None) -> None:
        if r is not None and valid(k, r, c, h, b):
            out.append((r, c, h, b))

    if k % 2:
        add(exact_div(51*P-210*k-240, 7), 2, m, None)
    if k % 4 == 2:
        add(exact_div(120*P-357*k-414, 14), 1, m+1, 0)
        add(exact_div(78*P-357*k-414, 14), 2, m, 0)
    for b in range(1, trailing_cap(k)+1):
        c = 1 if b % 2 else 2
        Q = 64 if c == 1 else 92
        L = 126*k+300+21*b
        if (1 << b) > 92+96*pow(3, m//b)*L:
            continue
        z = exact_div(Q*P+L, 7*(3*(1 << b)+1))
        if z is not None and z >= 6:
            add(exact_div(4*(c+3)*P-z-3*(m+c+3), 3), c, m, b)
    return out


if __name__ == "__main__":
    # Small sample for reproducibility, not a root-reachability experiment.
    for k in range(12):
        rows = candidates(k)
        print(k, trailing_cap(k), [(c,h,b) for _,c,h,b in rows])
