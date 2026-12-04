#!/usr/bin/env python3
"""Raw134 1LD: shared section trace and independent exact primitive checks.

No finite timeout is interpreted as nonhalting. Roster indices are one-based
data rows in raw134_ld_frontier.tsv, not global holdout IDs.
"""
from pathlib import Path
from collections import Counter
import argparse

HERE = Path(__file__).resolve().parent
ROSTER = [line.split() for line in (HERE/"raw134_ld_frontier.tsv").read_text().splitlines()[1:] if line.strip()]
EXPECTED = {
    1:171296,2:158184,3:157990,5:157796,6:158184,7:157990,
    8:157990,9:157796,10:171296,11:158572,12:157990,14:157796,
    15:158184,16:157990,17:158378,18:157796,19:184196,20:170890,
    21:209996,22:184372,23:183790,25:183596,26:183984,27:183790,
    28:184178,29:183596,30:171278,31:170890,33:170696,
    34:171084,35:170890,36:171084,
}
OPEN = [4,13,24,32,37,38,39,40]

def table(v):
    a,d,e,f=v
    return ["1RB",a,"1RC","0LB","0RD","---","1RE",d,"0RF",e,"1LD",f]

def moves(v):
    return [None if x=="---" else (int(x[0]),x[1]=="R",ord(x[2])-65) for x in table(v)]

def step(tab, q, l, r):
    # Nearest bit of l includes the scanned cell.  Absent high bits are zero.
    w,ri,q=tab[2*q+(l&1)]
    if ri:
        return q,((l>>1)<<2)|(w<<1)|(r&1),r>>1
    return q,l>>1,(r<<1)|w

def reach(tab, q, l, r, target, limit):
    for t in range(limit+1):
        if target is not None and (q,l,r)==target:
            return t,q,l,r
        if tab[2*q+(l&1)] is None:
            return (t,q,l,r) if target is None else None
        q,l,r=step(tab,q,l,r)
    return None

def section(l,r):
    # Here l excludes the scanned zero, and both stacks are nearest-first.
    # Return (next l,next r,tag,canonical ticks).  Only used tags enter the
    # shared certificate; the other two local branches are included for clarity.
    n=(l^(l+1)).bit_length()-1
    if r&2:
        return 1+2*(l>>(n+1)),((r>>2)*2+1)<<(n+1),"B",n+8
    if r&7==0:
        return 1+2*(l>>(n+1)),((r>>3)*4+3)<<(n+1),"Z",n+12
    if r&7==5:
        return 1+2*l,(r>>3)*4,"101",7
    if r&15==1:
        return 7+16*l,r>>4,"1000",4
    if r&15==9:
        return None,None,"gate1001",4
    if r&15==12:
        return 1+2*l,4+8*(r>>4),"R11",11
    if r&31==20:
        return 3+8*l,4*(r>>5),"R101",9
    if r&63==4:
        return 23+64*l,r>>6,"R1000",6
    if r&63==36:
        return None,None,"gate001001",6
    raise AssertionError((l,r))

def trace():
    l,r=3,0
    out=[]
    while True:
        l1,r1,k,c=section(l,r)
        out.append((l,r,k,c,l1,r1))
        if k.startswith("gate"):
            return out
        l,r=l1,r1

def primitive(v,limit):
    # Independent absolute-coordinate tape, no section or bit-stack arithmetic.
    tab=moves(v)
    q=h=0
    tape=set()
    for t in range(limit+1):
        m=tab[2*q+(h in tape)]
        if m is None:
            return t,q,h,len(tape),min(tape),max(tape)
        w,ri,q=m
        if w:tape.add(h)
        else:tape.discard(h)
        h+=1 if ri else -1
    return None

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--open-steps",type=int,default=0,
                        help="optional ordinary-step cutoff for the 8 unsolved rows")
    args=parser.parse_args()
    tr=trace()
    assert len(tr)==13200
    assert Counter(row[2] for row in tr)==Counter(Z=6450,B=97,R11=407,R101=6142,R1000=103,gate001001=1)
    assert sum(row[3] for row in tr)+2==157990
    assert all(r&3==3 for _,r,k,*_ in tr if k=="B")
    final=None
    for i,expected in EXPECTED.items():
        v=ROSTER[i-1]
        tab=moves(v)
        assert reach(tab,0,0,0,(2,6,0),2)[0]==2
        total=2
        deltas={}
        for l,r,k,c,l1,r1 in tr:
            target=None if k.startswith("gate") else (2,l1<<1,r1)
            got=reach(tab,2,l<<1,r,target,3*c+30)
            assert got is not None,(i,k,l,r)
            dt,q,el,er=got
            total+=dt
            deltas.setdefault(k,set()).add(dt-c)
            if target is None:
                assert q==2 and el&1==1
                if final is None: final=(q,el,er)
                assert (q,el,er)==final
        assert total==expected,(i,total,expected)
        assert all(len(s)==1 for s in deltas.values()),(i,deltas)
        independent=primitive(v,expected)
        assert independent==(expected,2,26,231,-302,35),(i,independent)
        print(i,"".join(table(v)),total,
              {k:next(iter(d)) for k,d in deltas.items()})
    assert sorted(set(range(1,41))-EXPECTED.keys())==OPEN
    if args.open_steps:
        for i in OPEN:
            print("OPEN_SCAN",i,primitive(ROSTER[i-1],args.open_steps))
    print("verified exact first C1 queries:",len(EXPECTED),"max",max(EXPECTED.values()))
if __name__=="__main__":
    main()
