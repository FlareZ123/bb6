#!/usr/bin/env python3
"""Exact P-only checker for the F421 flexible secondary recurrence.

This mirrors the Nat/list definitions in F421PairedProjection,
F421PairedSource, and F421SecondaryFlexible. It is a recurrence checker,
not a simulation of the full Turing machine.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Cell:
    p: int
    q: int


def pair_drain(h: int, r: int, cells: list[Cell]):
    out: list[Cell] = []
    for c in cells:
        if c.p <= h:
            h += c.p
            r += c.q + 4 * c.p
        else:
            out.append(Cell(c.p - h, c.q + 4 * h + r))
            h *= 2
            r = 0
    return out, h, r


def pair_shift(s: int, cells: list[Cell]):
    out = []
    for c in cells:
        out.append(Cell(c.p + s, max(0, c.q - 8 * s)))
        s *= 2
    return out


def pair_step(a: int, cells: list[Cell]):
    first, A, rA = pair_drain(2, 0, cells)
    second, B, rB = pair_drain(2, 0, first)
    N = 8 * (2 ** len(second))
    ghost = Cell(2 ** len(second) + A + B,
                 max(0, a + 4 * (A + B) + rA + rB - N))
    out = pair_shift(1, second) + [ghost]
    return out, 8 * (2 ** len(out)) - 1


def pair_iter(n: int, a: int, cells: list[Cell]):
    for _ in range(n):
        cells, a = pair_step(a, cells)
    return cells, a


def zero_head(a: int, cells: list[Cell]):
    survivors, A, rA = pair_drain(2, 0, cells)
    N = 8 * (2 ** len(survivors))
    ghost = Cell(2 ** len(survivors) + A,
                 max(0, a + 4 * A + rA - N))
    return pair_shift(1, survivors) + [ghost]


def epoch_p_runs(M: int, S: int):
    head, _ = pair_iter(S, 15, [Cell(5, 15)])
    zhead = zero_head(8 * (2 ** len(head)) - 1, head)
    return [38 * M - 2 + 2 * S, 20 * M - 4 + 4 * S] + [c.q + 1 for c in zhead]


def p_only_drain(ps: list[int]):
    h = 0
    survivors: list[int] = []
    for i, p in enumerate(ps):
        if p < 1:
            return None, h, ("p-lower", i, p, h, 2 * h + 1)
        threshold = 2 * h + 1
        if p <= threshold:
            if p % 2 == 0:
                return None, h, ("odd-terminal-obstruction", i, p, h, threshold)
            h += (p + 1) // 2
        else:
            residual = p - threshold
            if residual < 3:
                return None, h, ("survivor-lower", i, p, h, threshold, residual)
            survivors.append(residual)
            h = threshold
    return survivors, h, None


def p_only_flex_step(P: list[int]):
    a = 2 * (2 ** len(P)) - 1
    survivors, H, failure = p_only_drain([max(0, p - 1) for p in P])
    if failure is not None:
        return None, failure
    return survivors + [a + 3 + 2 * H], None


def check(M: int, S: int, safe_cycles: int):
    P = epoch_p_runs(M, S)
    print(f"source parameters: M={M}, S={S}")
    print(f"initial P vector ({len(P)} entries): {P}")
    for cycle in range(safe_cycles + 1):
        _, _, failure = p_only_drain([max(0, p - 1) for p in P])
        if failure is not None:
            kind, index, p, h, threshold, *extra = failure
            print(f"first obstruction: cycle={cycle}, row={index}")
            print(f"kind={kind}; P={p + 1}; dec(P)={p}; h={h}; threshold={threshold}")
            if extra:
                print(f"extra={extra}")
            return cycle, failure
        if cycle == safe_cycles:
            print(f"all {safe_cycles + 1} checked drains are safe")
            return None
        P, failure = p_only_flex_step(P)
        assert failure is None
    raise AssertionError("unreachable")


if __name__ == "__main__":
    cycle, failure = check(128, 63, 80)
    assert cycle == 80
    assert failure == ("odd-terminal-obstruction", 10, 1020, 1023, 2047)
