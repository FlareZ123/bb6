"""Exact low-prefix search of every second word with 1..length digits.

Search once per total weighted digit count, not once per (length,count).
Stopping at count=total is complete: all subsequent digits must be zero.
"""
from triple_resonance_search import first_data, is_cantor, solve
from prefix_gap_search import separation
from time import monotonic
import json
import sys


def solve_all(mask, length, minscale=1):
    c, n_first, q = first_data(mask)
    if n_first % 2 == 0:
        return 0, 0, []
    assert q % 3 == 0 and q % 4 == n_first % 4
    modulus = 4*c
    residue = ((9*c*c-2*q)//3 * pow(9, -1, modulus)) % modulus
    weights = [1 + r % 2 for r in range(length)]
    remaining = [sum(weights[r:]) for r in range(length+1)]
    inverse = [0, 0] + [pow(27*c, -1, 4**(p-1)) for p in range(2, length+1)]
    powers = [4**r for r in range(length)]
    nodes = full = 0
    hits = []
    for total in range(1, sum(weights)+1):
        ell = -9*c*c + 6*q + c*(23-4*n_first+4*total)
        f1 = 4*(81+ell)-108*c
        stack = [(1, 1, 1, f1)]
        while stack:
            p, b, n, f = stack.pop()
            nodes += 1
            if n == total:
                if b % modulus != residue:
                    continue
                m, rem = divmod(27*b-9*c*c+2*q, 12*c)
                assert rem == 0
                if m < minscale:
                    continue
                full += 1
                third, rem = divmod(f, 216*c)
                if rem == 0 and is_cantor(third):
                    hits.append(dict(first_mask=mask, B=b, m=m, delta=f//c+72, third=third))
                continue
            if p == length:
                continue
            shift = 2*(p-1)
            iv = inverse[p+1]
            if n+remaining[p+1] >= total and ((f//8*iv)>>shift)&3 <= 1:
                stack.append((p+1, b, n, f))
            nn = n+weights[p]
            if nn <= total and nn+remaining[p+1] >= total:
                h = powers[p]
                # Exact numerator increment, using the new weighted count.
                ff = f+h*(486*b+243*h+3*ell+81-c*(18*p+(45 if p%2 else 21)+12*nn))
                assert ff % 8 == 0
                if ((ff//8*iv)>>shift)&3 <= 1:
                    stack.append((p+1, b+h, nn, ff))
    return nodes, full, hits


def cutoff(mask, max_depth):
    c, n, q = first_data(mask)
    k = mask.bit_length()-1
    a = 4**k
    d, g, r = separation(a, c, max_depth)
    if d is None:
        return None

    def err(ell):
        lmax = 9*c*c+6*q+c*(23+4*n+8*(ell+1))
        return 81+4*lmax+75*c+c*(42*ell+69)

    ell = max(d, (k+d+3)//2)
    while 243*4**ell < 100*err(ell) or 8*a*err(ell) >= 81*4**ell*g:
        ell += 1
    assert 2*ell-k-2 >= d
    assert err(ell+1)-err(ell) <= 3*err(ell)
    return d, g, r, ell


if __name__ == '__main__':
    if sys.argv[1] == 'test':
        for mask in (3, 6, 14, 56, 63, 126):
            for length in (1, 2, 3, 8, 12, 25):
                old = [solve(mask, l) for l in range(1, length+1)]
                new = solve_all(mask, length)
                assert sum(x[1] for x in old) == new[1], (mask, length)
                assert sorted((h['B'], h['third']) for x in old for h in x[2]) == sorted((h['B'], h['third']) for h in new[2])
        print('cross-check passed')
    else:
        mask = int(sys.argv[1])
        t = monotonic()
        result = cutoff(mask, 1024)
        if result is None:
            print(json.dumps(dict(mask=mask, inconclusive=True)))
            sys.exit(0)
        d, g, r, ell = result
        print('cutoff', d, ell, r, 'gap', g, flush=True)
        nodes, survivors, hits = solve_all(mask, ell)
        print(json.dumps(dict(mask=mask, depth=d, cutoff=ell, rectangles=r, nodes=nodes, survivors=survivors, hits=hits, seconds=monotonic()-t)))
