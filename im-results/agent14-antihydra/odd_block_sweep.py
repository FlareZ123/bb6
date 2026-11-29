#!/usr/bin/env python3
"""Reproducible finite exploration of the Antihydra odd-to-odd block map.

This is computational evidence only; it does not prove the return inequality.
"""
from __future__ import annotations

import argparse


def v2(n: int) -> int:
    if n <= 0:
        raise ValueError("v2 is only used here on positive integers")
    return (n & -n).bit_length() - 1


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--blocks", type=int, default=20_000)
    args = parser.parse_args()

    # The original recurrence reaches (odd state, credit) = (27, 6)
    # after three even transitions from (8, 0).
    x, credit = 27, 6
    min_surplus = (credit - v2(x - 1), 0)
    max_v = max_k = 0
    sum_v = sum_k = 0
    prefix = []

    for j in range(args.blocks):
        if x <= 1 or x % 2 != 1 or credit < 0:
            raise AssertionError((j, x, credit))
        V = v2(x - 1)
        m = (x - 1) >> V
        if m % 2 != 1:
            raise AssertionError((j, "odd part of x-1", x, V, m))
        y = 1 + pow(3, V) * m
        k = v2(y)
        z = y >> k
        if k < 1 or z % 2 != 1:
            raise AssertionError((j, "even-run decomposition", y, k, z))

        surplus = credit - V
        if surplus < min_surplus[0]:
            min_surplus = (surplus, j)
        if surplus < 0:
            raise AssertionError((j, "block starts below its odd-run requirement", credit, V))

        if j < 12:
            prefix.append((j, x, credit, V, m, k, z, credit - V))
        max_v = max(max_v, V)
        max_k = max(max_k, k)
        sum_v += V
        sum_k += k

        # Exact block theorem: V odd transitions, then k even transitions.
        credit = credit - V + 2 * k
        x = pow(3, k) * z

    Vlast = v2(x - 1)
    final_surplus = credit - Vlast
    print(f"blocks={args.blocks}")
    print(f"final_x_bits={x.bit_length()} final_credit={credit} next_V={Vlast} final_surplus={final_surplus}")
    print(f"min_start_surplus={min_surplus[0]} at_block={min_surplus[1]}")
    print(f"max_V={max_v} max_k={max_k} mean_V={sum_v/args.blocks:.6f} mean_k={sum_k/args.blocks:.6f}")
    print("first_blocks=(index,x,credit,V,m,k,z,surplus)")
    for row in prefix:
        print(row)


if __name__ == "__main__":
    main()
