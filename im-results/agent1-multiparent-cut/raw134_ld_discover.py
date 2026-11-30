#!/usr/bin/env python3
"""Reproduce Raw134 1LD candidate discovery; no result is a trusted proof."""
import argparse, subprocess, tempfile, sys
from pathlib import Path
from generate_late_state_far import decode, enters, gs, SPECS, EXTRA_SPECS, block_rle
from far_compress import valid
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"agent13-block-far"))
from generate_multi import generate

PARENT="1RB---1RC---0RD---1RE---0RF---1LD---"
def scan(binary,work,h):
    import os
    empty=work/"empty"; empty.write_text("")
    prefix=work/str(h)
    subprocess.run([str(binary),PARENT,"6",str(h),"6",str(empty),str(empty),str(prefix)],check=True,
                   env=dict(os.environ,BB6_SCAN_DEPTH_BOUNDARY="1"))
    return set(Path(str(prefix)+".open").read_text().split())

def main():
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp); binary=work/"discover"
        subprocess.run(["g++","-O3","-std=c++17","-I",str(HERE.parent/"agent32-linear-side-cycle"),
                        str(HERE/"discover.cpp"),"-o",str(binary)],check=True)
        a,b=scan(binary,work,2000),scan(binary,work,15000)
        assert len(a)==16269 and len(b)==16200 and b<=a
        hard=[]
        counts=[0,0]
        for t in sorted(a):
            row=decode(t)
            if enters(row,2000):
                counts[0]+=1; continue
            for s in SPECS:
                cert=gs.learn(row,getattr(gs,s[0])(*s[1:]),limit=20000)
                if cert is not None:
                    assert valid(row,cert)
                    counts[1]+=1; break
            else:
                hard.append(t)
        assert counts==[5542,10582] and len(hard)==145, (counts,len(hard))
        hard=[t for t in hard if t in b]
        assert len(hard)==135
        rest=[]
        for t in hard:
            row=decode(t)
            for s in EXTRA_SPECS[:150]:
                cert=gs.learn(row,block_rle(*s[1:]),limit=12000)
                if cert is not None:
                    assert valid(row,cert); break
            else:
                rest.append(t)
        assert len(rest)==43,len(rest)
        recipes=[
            ("1RB0LA1RC1LA0RD0RF1RE---0RF0LB1LD1RA",2,3,True),
            ("1RB0LE1RC1RC0RD---1RE1LD0RF0LF1LD1LA",1,3,False),
            ("1RB0LF1RC---0RD0RB1RE0LA0RF1RF1LD0RE",4,8,False)]
        for t,w,n,flip in recipes:
            assert t in rest
            generate(t,work,width=w,runs=n,cap=1,mod=1,flip=flip,left_mode="suffix",data_only=True)
            rest.remove(t)
        expected={"1RB"+a+"1RC0LB0RD---1RE"+d+"0RF"+e+"1LD"+f
                  for a,d,e,f in (line.split() for line in (HERE/"raw134_ld_frontier.tsv").read_text().splitlines()[1:])}
        assert set(rest)==expected and len(rest)==40
        print("40 exact candidate residuals; no accepted Cover")
if __name__=="__main__":
    main()
