"""Complete finite search of the exact *necessary* triple-resonance arithmetic.

An input mask is the binary encoding of a base-four 0/1 word, low digit first.
Leading zeros have no effect. Search exact second word lengths 1..--max-length.
No machine reachability or separation is claimed for a numerical hit.
"""
import argparse
import json
from time import monotonic


def cantor(mask):
    return sum(4**r for r in range(mask.bit_length()) if mask >> r & 1)


def first_data(mask):
    n = a = 0
    for r in reversed(range(mask.bit_length())):
        if mask >> r & 1:
            a += 4**r * (36*r + (46 if r % 2 else 20) + 12*n)
            n += 1 + r % 2
    return 1 + 12*cantor(mask), n, n+a


def is_cantor(x):
    if x < 0:
        return False
    while x:
        if x % 4 > 1:
            return False
        x //= 4
    return True


def solve(mask, length, minscale=1):
    c, n_first, q = first_data(mask)
    if n_first % 2 == 0:
        return 0, 0, []  # exact scale equation and B%4=1 force N odd
    assert q % 3 == 0 and q % 4 == n_first % 4
    modulus = 4*c
    residue = ((9*c*c-2*q)//3 * pow(9, -1, modulus)) % modulus
    assert residue % 4 == 1
    weights = [1 + r % 2 for r in range(length)]
    remaining = [sum(weights[r:]) for r in range(length+1)]
    inverse = [0, 0] + [pow(27*c, -1, 4**(p-1)) for p in range(2, length+1)]
    powers = [4**r for r in range(length)]
    nodes = full = 0
    hits = []
    for total in range(1, sum(weights)+1):
        ell = -9*c*c + 6*q + c*(23-4*n_first+4*total)
        stack = [(1, 1, 33, 1)]  # prefix length, B, P', prefix count
        while stack:
            p, b, pp, n = stack.pop()
            nodes += 1
            if p == length:
                if n != total or b % modulus != residue:
                    continue
                m, rem = divmod(27*b-9*c*c+2*q, 12*c)
                assert rem == 0
                if m < minscale:
                    continue
                full += 1
                f = (3*b+1)*(81*b+ell)-75*c-c*pp
                delta, rem = divmod(f, c)
                assert rem == 0
                delta += 72
                assert delta % 8 == 0
                third, rem = divmod(delta-72, 216)
                if rem == 0 and is_cantor(third):
                    hits.append(dict(first_mask=mask, B=b, m=m, delta=delta, third=third))
                continue
            for bit in ([1] if p == length-1 else [0, 1]):
                nn = n + weights[p]*bit
                if nn > total or nn+remaining[p+1] < total:
                    continue
                bb = b + bit*powers[p]
                pp2 = pp + bit*powers[p]*(18*p+(45 if p%2 else 21)+12*nn)
                f = (3*bb+1)*(81*bb+ell)-75*c-c*pp2
                assert f % 8 == 0
                # prefix_necessary in BB429TripleFilter.lean
                digit = ((f//8 * inverse[p+1]) >> (2*(p-1))) & 3
                if digit <= 1:
                    stack.append((p+1, bb, pp2, nn))
    return nodes, full, hits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first-masks', nargs='+', type=int, required=True)
    parser.add_argument('--max-length', type=int, required=True)
    parser.add_argument('--min-scale', type=int, default=1)
    args = parser.parse_args()
    assert all(mask > 0 for mask in args.first_masks) and args.max_length >= 1
    start = monotonic()
    for mask in args.first_masks:
        nodes = full = 0
        hits = []
        for length in range(1, args.max_length+1):
            a, b, c = solve(mask, length, args.min_scale)
            nodes += a
            full += b
            hits.extend(c)
        print(json.dumps(dict(first_mask=mask, max_length=args.max_length,
                              min_scale=args.min_scale, nodes=nodes,
                              full_survivors=full, hits=hits)), flush=True)
    print('elapsed_seconds', round(monotonic()-start, 3), flush=True)


if __name__ == '__main__':
    main()
