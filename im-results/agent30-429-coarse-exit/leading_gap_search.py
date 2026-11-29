"""Finite arithmetic decision for a fixed leading-10 first Cantor word.

The high-length exclusion is BB429LeadingGap.lean plus the explicit
digit bounds in DoubleResonance.md. The remaining low lengths are searched
by the exact necessary-condition enumerator. This is not a raw-TM verdict.
"""
import argparse
import json
from triple_resonance_search import first_data, solve


def analyze(mask):
    c, n, q = first_data(mask)
    k = mask.bit_length() - 1
    a = 4**k
    if not 12*a <= c or not 4*c <= 53*a:
        raise ValueError("first word outside the proved leading-gap sector")
    if n % 2 == 0:
        return {"mask": mask, "excluded_by": "even first weighted parity"}

    def budget(ell):
        lmax = 9*c*c + 6*q + c*(23+4*n+8*(ell+1))
        s = 42*ell+69
        return 100*(81+4*lmax+75*c+c*s)

    ell = (k+3)//2
    while 243*4**ell < budget(ell):
        ell += 1
    assert 2*ell >= k+2
    assert budget(ell+1)-budget(ell) <= 3*budget(ell)
    nodes = survivors = 0
    hits = []
    for length in range(1, ell+1):
        a, b, h = solve(mask, length, 1)
        nodes += a
        survivors += b
        hits.extend(h)
    return {"mask": mask, "c": c, "N": n, "Q": q, "cutoff": ell,
            "power_budget": 243*4**ell, "linear_budget": budget(ell),
            "nodes": nodes, "survivors": survivors, "hits": hits,
            "all_lengths_excluded": not hits}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("masks", nargs="+", type=int)
    for mask in parser.parse_args().masks:
        if mask <= 0:
            parser.error("masks must be positive")
        print(json.dumps(analyze(mask)), flush=True)
