"""Reproduce fixed first-word certificates and exact finite complements."""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
from prefix_gap_search import separation
from triple_resonance_search import first_data
from all_lengths import solve_all

def verify(lean=False):
    rows = [{k: int(v) for k, v in row.items()} for row in
            csv.DictReader(Path(__file__).with_name("fixed_roster.csv").open())]
    assert [row["mask"] for row in rows] == [m for m in range(1, 128) if first_data(m)[1] % 2]
    if lean:
        print("import BB429FiniteScan\nopen BB429.DoubleResonance\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 10000")
    total_nodes = total_survivors = 0
    for row in rows:
        mask,c,N,Q,k,d,r,e = (row[x] for x in ("mask","c","N","Q","k","depth","r","cutoff"))
        assert (c,N,Q) == first_data(mask)
        assert k == mask.bit_length()-1
        depth,gap,rectangles = separation(4**k,c,d)
        assert depth == d and gap >= Fraction(1,4**r)
        assert rectangles == row["rectangles"]
        E = 81+4*(9*c*c+6*Q+c*(23+4*N+8*(e+1)))+75*c+c*(42*e+69)
        assert d <= e and d <= 2*e-k-2
        assert 100*E <= 243*4**e and 8*4**k*E*4**r < 81*4**e
        if lean:
            print(f"#eval ({mask}, scanAll {c} {N} {Q} {pow(27*c,-1,4**(e-1))} {e} {2*e+16})")
            continue
        nodes,survivors,hits = solve_all(mask,e,1)
        assert (nodes,survivors,hits) == (row["nodes"],row["survivors"],[])
        total_nodes += nodes
        total_survivors += survivors
        print(mask,nodes,survivors,flush=True)
    if not lean:
        assert (total_nodes,total_survivors) == (9981750,14)
        print("Verified",len(rows),"all-length exclusions",total_nodes,total_survivors)

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true",help="emit Lean evaluator inputs instead of Python finite scan")
    verify(parser.parse_args().lean)
