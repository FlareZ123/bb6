"""Exact high-prefix separation + finite low-prefix search for fixed first C.

A finite disjoint rectangle cover yields a rational positive gap uniformly
across arbitrarily long second and third words. No float arithmetic.
A remaining frontier is inconclusive; it does not imply any actual hit.
"""
import argparse
import json
from fractions import Fraction
from triple_resonance_search import first_data, solve


def separation(a, c, max_depth):
    frontier = [(1, 1)]
    gap = None
    examined = 0
    for d in range(max_depth+1):
        t = 4**d
        keep = []
        for p, q in frontier:
            lo = 162*a*p*p - 3*c*t*(3*q+1)
            hi = 18*a*(3*p+1)**2 - 9*c*t*q
            examined += 1
            if lo > 0 or hi < 0:
                g = Fraction(max(lo, -hi), 9*t*t)
                gap = g if gap is None else min(gap, g)
            else:
                keep.append((p, q))
        if not keep:
            return d, gap, examined
        frontier = [(4*p+i, 4*q+j) for p,q in keep
                    for i in (0,1) for j in (0,1)]
    return None, None, examined


def analyze(mask, max_depth):
    c, n, q = first_data(mask)
    k = mask.bit_length()-1
    a = 4**k
    assert 12*a <= c <= 17*a
    if n % 2 == 0:
        return {"mask": mask, "excluded_by": "even first weighted parity"}
    depth, gap, rectangles = separation(a, c, max_depth)
    if depth is None:
        return {"mask": mask, "inconclusive": True, "rectangles": rectangles}

    def error(ell):
        lmax = 9*c*c+6*q+c*(23+4*n+8*(ell+1))
        return 81+4*lmax+75*c+c*(42*ell+69)

    # j = 2ell-k-2. Both normalized words need depth leading digits.
    ell = max(depth, (k+depth+3)//2)
    while 243*4**ell < 100*error(ell) or 8*a*error(ell) >= 81*4**ell*gap:
        ell += 1
    assert 2*ell-k-2 >= depth
    assert error(ell+1)-error(ell) <= 3*error(ell)
    nodes = survivors = 0
    hits = []
    for length in range(1, ell+1):
        x, y, z = solve(mask, length, 1)
        nodes += x
        survivors += y
        hits.extend(z)
    return {"mask": mask, "c": c, "N": n, "Q": q, "depth": depth,
            "gap": str(gap), "rectangles": rectangles, "cutoff": ell,
            "error": error(ell), "nodes": nodes, "survivors": survivors,
            "hits": hits, "all_lengths_excluded": not hits}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('masks', nargs='+', type=int)
    parser.add_argument('--max-depth', type=int, default=24)
    args = parser.parse_args()
    for mask in args.masks:
        if mask <= 0 or args.max_depth < 0:
            parser.error('positive masks and nonnegative depth required')
        print(json.dumps(analyze(mask, args.max_depth)), flush=True)
