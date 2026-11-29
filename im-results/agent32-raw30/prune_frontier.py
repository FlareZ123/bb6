#!/usr/bin/env python3
"""Exact preorder frontier census with ancestor Covers. No proof checking.
Run in the improved4 reproduction directory after generating root3.tsv,
closures4.manifest. Distinguish discovery diagnostics from accepted Covers.
"""
import sys
from pathlib import Path
src=iter(Path(sys.argv[1]).read_text().splitlines())
closed={line.split()[0] for line in Path(sys.argv[2]).read_text().splitlines() if line.strip()}
assert len(closed)==51
old=[]
pruned=[]
candidate=[]
roots=["0LD","1LC","1LD","1RD","0RE","1RE","0LA"]
root="1RB---1RC---0RD---1LB---------------"
seen=set()
per={r:[0,0] for r in roots}

def visit(table,cut,holes,mult):
    row=next(src).split()
    assert row[0]==table and int(row[1])==cut
    typ=int(row[2])
    if typ==0:
        if table in closed:
            seen.add(table)
            return
        item=(table,mult*25**holes)
        old.append(item)
        b1=table[9:12]
        if table[15:18]=="0LB" and b1 in roots:
            per[b1][0]+=1
            per[b1][1]+=item[1]
            return
        pruned.append(item)
        if table[15:18]=="1LB" and b1=="0RD":
            candidate.append(item)
    elif typ==4:
        slot=int(row[4])
        assert table[3*slot:3*slot+3]=="---"
        for q in range(min(cut,5)+1):
            for w in range(2):
                for r in range(2):
                    a=f'{w}{"R" if r else "L"}{chr(65+q)}'
                    t=table[:3*slot]+a+table[3*slot+3:]
                    visit(t,max(cut,q+1),holes-1,mult*(6-cut if q==cut else 1))

visit(root,4,8,1)
assert next(src,None) is None
assert seen==closed
def totals(xs):
    return len(xs),sum(m for _,m in xs)
assert totals(old)==(2028,36933593750)
assert totals(pruned)==(1976,36005859375)
assert totals(candidate)==(4,78125000)
print("old",totals(old),"pruned",totals(pruned),"new-candidate-only",totals(candidate))
print("accepted ancestor reductions",per)
if len(sys.argv)>3:
    Path(sys.argv[3]).write_text("".join(f"{t} {m}\n" for t,m in pruned))
