"""Exact primitive replay of row44's four-case recurrence; tests, not the proof."""
import random
from itertools import groupby
M="1RB0RF1RC1LE0RD1RE1LB---0LA0RA1LD0LF"
RULES=[
(0,"11","",0,"","01",6),(0,"101","",0,"","111",5),(0,"100","0",0,"0111","",9),(0,"100","1",0,"111","0",10),
(0,"0","10",0,"011","",6),(0,"0","11",0,"11","0",7),(0,"0","0",1,"11","",5),
(1,"","10",0,"00","",4),(1,"","11",0,"0","0",5),(1,"","010",0,"110","",5),
(1,"","0110",1,"1110","",4),(1,"","01110",0,"01110","",5),(1,"","01111",0,"1110","0",6),
(1,"","0000",0,"1110","",8),(1,"","00010",1,"11110","",7),(1,"","000110",0,"011110","",8),(1,"","000111",0,"11110","0",9)]
def primitive(q,L,R,t):
    L=list(map(int,L))[::-1]; R=list(map(int,R))[::-1]
    for _ in range(t):
        b=L.pop() if L else 0
        a=M[3*(2*q+b):3*(2*q+b)+3]
        assert a!="---"
        w=int(a[0]);q=ord(a[2])-65
        if a[1]=="R":
            L.append(w);L.append(R.pop() if R else 0)
        else:R.append(w)
    return q,"".join(map(str,L[::-1])).rstrip("0"),"".join(map(str,R[::-1])).rstrip("0")
def word(runs):return "0".join("1"*n for n in runs)
def step(q,l,r):
    for a,lp,rp,b,lo,ro,c in RULES:
        if q==a and (l+"0"*len(lp)).startswith(lp) and (r+"0"*len(rp)).startswith(rp):
            return b,(lo+l[len(lp):]).rstrip("0"),(ro+r[len(rp):]).rstrip("0"),c
    raise ValueError((q,l,r))
def epoch(runs):
    q,l,r,t=1,word(runs),"",0
    for _ in range(100000):
        q,l,r,c=step(q,l,r);t+=c
        if q==1 and not r:return tuple(len(list(g)) for b,g in groupby(l) if b=="1"),t
    raise RuntimeError("macro limit")
def predict(runs):
    a,*tail=runs[:-1]
    add=(19,) if runs[-1]==6 else (20,6)
    if a>=6:return (2,a-4,*tail,*add)
    if a==4:return (2,tail[0]+2,*tail[1:],*add)
    if a==2 and tail[0]>=4:return (tail[0],tail[1]+2,*tail[2:],*add)
    if a==2 and tail[0]==2:return (2,tail[1]-4,tail[2]+6,*tail[3:],*add)
assert primitive(0,"","",18074)==(0,"00"+word((2,34,20,20,20,20,20,6)),"")
rng=random.Random(44)
for j in range(150):
    body=[2*rng.randint(4,25) for _ in range(rng.randint(4,9))]
    pre=[2,rng.choice([2,4,6,8,20])] if j%2 else [rng.choice([4,6,8,10,20])]
    x=tuple(pre+body+[rng.choice([6,19])])
    got,t=epoch(x)
    assert got==predict(x),(x,got,predict(x))
    assert primitive(0,"00"+word(x),"",t)==(0,"00"+word(got),"")
print("150 exact primitive return tests passed")
