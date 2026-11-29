#!/usr/bin/env python3
"""Check the tree-width/left-branch-count inequality for the 3/2 tree at 7.

At depth n the descendants of a root form a consecutive interval
[L_n, L_n+W_n-1].  The leftmost node follows L_{n+1}=ceil(3 L_n/2).
Every even node has two children and every odd node one, so
W_{n+1}=ceil(3 W_n/2) if L_n is even and floor(3 W_n/2) otherwise.

E_n counts even leftmost nodes among L_0,...,L_{n-1}.  The exploratory
conjecture is W_n >= 2**E_n for every n.  This script checks a finite prefix;
it is not a proof.
"""
import argparse
import math

parser = argparse.ArgumentParser()
parser.add_argument("--steps", type=int, default=200_000)
args = parser.parse_args()

left, width, even_branches = 7, 1, 0
min_log_ratio, min_index = 0.0, 0
first_failure = None

for n in range(args.steps + 1):
    log_ratio = math.log2(width) - even_branches
    if log_ratio < min_log_ratio:
        min_log_ratio, min_index = log_ratio, n
    if width < (1 << even_branches):
        first_failure = (n, left, width.bit_length(), even_branches)
        break
    if n == args.steps:
        break
    if left % 2 == 0:
        even_branches += 1
        width += (width + 1) // 2
    else:
        width += width // 2
    left = (3 * left + 1) // 2

print(f"steps={n}")
print(f"first_failure={first_failure}")
print(f"min_log2(width)-E={min_log_ratio:.12g} at n={min_index}")
print(f"left_bits={left.bit_length()}")
print(f"width_bits={width.bit_length()}")
print(f"E={even_branches}")
print(f"S=n-E={n-even_branches}")
