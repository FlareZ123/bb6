"""Exact inverse enumeration of two-interior-Far F321 dangerous feeders.

The local Lean theorem supplies all uniform exponent bounds and necessary
identities. Python reconstructs and replays each candidate with integer guards.
Equal boundaries are excluded by the prior root Phase6 result, not this file.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Feeder:
    r: int
    c: int
    h: int
    b: int
    t: int
    boundary: str


def exact_div(n: int, d: int) -> int | None:
    q, rem = divmod(n, d)
    return q if q >= 0 and rem == 0 else None


def high(a: int, d: int, n: int) -> tuple[int, int] | None:
    # The first coordinate decreases strictly at each High step. Thus the
    # final nonnegative first counter is equivalent to all n High guards.
    D = ((d + 3) << n) - 3
    A = a + d + n - D
    return (A, D) if A >= 0 else None


def interior_far(a: int, d: int) -> tuple[int, int] | None:
    D = d - 3 * a
    return (4 * a + 6, D) if D >= 3 else None


def boundary(a: int, d: int) -> str | None:
    if d == 3 * a + 1:
        return "FarOne"
    if a < d <= 3 * a and (d - a) % 2 == 1:
        return "MiddleOdd"
    return None


def replay(r: int, c: int, h: int, b: int, t: int) -> tuple[int, int, str] | None:
    state = (r, c)
    for op, n in ((high, h), (interior_far, None), (high, b),
                  (interior_far, None), (high, t)):
        state = op(*state, n) if n is not None else op(*state)
        if state is None:
            return None
    A, D = state
    kind = boundary(A, D)
    return (A, D, kind) if kind is not None else None


def inverse(A: int, c: int, h: int, b: int, t: int) -> int | None:
    W = (c + 3) << h
    T = 1 << t
    M = (4 << b) + 1
    K = 4 * W + 18 + 3 * b
    C = 4 * W + 36 + 3 * b + 3 * t - 3 * A
    z = exact_div(C + 3 * T * K, 1 + 3 * T * M)
    if z is None or z < 6:
        return None
    y = M * z - K
    if y < 6:
        return None
    return exact_div(4 * W - z - 3 * (h + c + 3), 3)


def candidates(k: int, root_parity: bool = True) -> list[Feeder]:
    if k < 0:
        raise ValueError("k must be nonnegative")
    m = 24 * k + 21
    P = 1 << m
    A = exact_div(16 * P - 42 * k - 58, 7)
    assert A is not None
    result = []
    for c, h in ((1, m), (1, m + 1), (2, m)):
        for b in range(m + 1):
            for t in range(m + 1):
                L = 126 * k + 426 + 21 * (b + t)
                if b + t >= m + 6 and (1 << t) > L:
                    continue
                if t == 0 and (k % 2 or (b == 0 and k % 8 != 2)):
                    continue
                if root_parity and t > 0 and (b + t - h - c - 3) % 2:
                    continue
                r = inverse(A, c, h, b, t)
                if r is None:
                    continue
                if root_parity and (r % 2 or (c == 2 and r % 4 != 2)):
                    continue
                state = replay(r, c, h, b, t)
                if state is not None and state[0] == A:
                    result.append(Feeder(r, c, h, b, t, state[2]))
    return result


def direct_step(a: int, d: int) -> tuple[str, int, int]:
    if a >= d + 2:
        return "H", a - d - 2, 2 * d + 3
    if a == d + 1:
        return "Halt", a, d
    if a == d:
        return "Equal", 2 * a + 4, 1
    if d >= 3 * a + 1:
        D = d - 3 * a
        return ("F" if D >= 3 else f"Far{D}"), 4 * a + 6, D
    D = 1 if (d - a) % 2 else 2
    return ("MiddleOdd" if D == 1 else "MiddleEven"), 4 * a + 6, D


def test() -> None:
    matched = 0
    for c in (1, 2):
        for r in range(1, 20_001):
            a, d = r, c
            lengths = [0, 0, 0]
            fars = 0
            for _ in range(200):
                op, A, D = direct_step(a, d)
                if op == "H":
                    lengths[fars] += 1
                elif op == "F":
                    if fars == 2:
                        break
                    fars += 1
                else:
                    if fars == 2 and op in ("Far1", "MiddleOdd"):
                        h, b, t = lengths
                        assert inverse(a, c, h, b, t) == r
                        assert replay(r, c, h, b, t) == (a, d, "FarOne" if op == "Far1" else op)
                        matched += 1
                    break
                a, d = A, D
    assert matched > 0
    print(f"direct inverse/replay cross-check: {matched} genuine two-Far feeders")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-k", type=int, default=12)
    args = parser.parse_args()
    test()
    for k in range(args.max_k + 1):
        rows = candidates(k)
        print(k, [(f.c, f.h, f.b, f.t, f.boundary) for f in rows])
