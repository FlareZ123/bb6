"""Candidate symbolic transfers for three related Raw44 holdouts.

Usage: python discover_variable_sweeps.py [594 601 647]
Writes multipump<ID>-<case>.json in current directory.
Every variable block is opaque to primitive steps. A sweep transfers a single
block with both surrounding tails protected by sentinels; replay is intended
for the Lean sweepR/sweepL lemmas. Not a kernel certificate.
"""
import json, sys
from functools import lru_cache
from pathlib import Path

M={
 594:"1RB0RF_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA",
 601:"1RB1LC_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA",
 647:"1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1LF_0LB1RA",
}
P='00111';Q='000111';D='00000111';E='000000111';A=D*2+P+Q*2+P

def parse(t):
    t=t.replace('_','')
    return [None if x=='---' else (x[0],x[1]=='R',ord(x[2])-65)
            for x in [t[i:i+3] for i in range(0,36,3)]]

def step(p,c):
    q,l,r=c
    if l.startswith('L'):return None,'L'
    m=p[2*q+int(l[0] if l else '0')]
    if m is None:return None,'hole'
    w,d,q=m
    if d and r.startswith('R'):return None,'R'
    return ((q,(r[0] if r else '0')+w+l[1:],r[1:]) if d else (q,l[1:],w+r)),None

def push(w,s):return (s+w[0],*w[1:])

def pop(w):
    if w[0]:return w[0][0],(w[0][1:],*w[1:])
    if len(w)==1:return '0',w
    return None

@lru_cache(None)
def local(q,lp,rp,B,side):
    l=lp+(B if side=='L' else '')+'L'
    r=rp+(B if side=='R' else '')+'R'
    c=(q,l,r)
    for k in range(1,2001):
        c,e=step(p,c)
        if e:return None
        s,l,r=c
        if s!=q:continue
        if side=='R' and r==rp+'R' and l.startswith(lp) and len(l)>len(lp)+1:
            return k,l[len(lp):-1]
        if side=='L' and l==lp+'L' and r.startswith(rp) and len(r)>len(rp)+1:
            return k,r[len(rp):-1]
    return None

def primitive(z):
    q,l,r=z;v=pop(l)
    if v is None:return None
    a,l=v;mv=p[2*q+int(a)]
    if mv is None:return None
    w,d,q=mv
    if d:
        v=pop(r)
        if v is None:return None
        b,r=v;return q,push(l,b+w),r
    return q,l,push(r,w)

def norm(w):
    if len(w)==1:return w
    pre,(v,B),*post=w;move=''
    while pre and B and pre[-1]==B[-1]:
        x=pre[-1];pre=pre[:-1];B=x+B[:-1];move=x+move
    return (pre,(v,B),*norm(push(tuple(post),move)))

def do_sweep(z):
    q,l,r=z
    for side,w,other in [('R',r,l),('L',l,r)]:
        if len(w)<3:continue
        rp,(v,B),*R=w
        for j in range(len(other[0])+1):
            lp=other[0][:j];L=(other[0][j:],*other[1:])
            if side=='R':
                res=local(q,lp,rp,B,'R')
                if res:
                    k,O=res;return (q,(lp,(v,O),*L),push(tuple(R),rp)),['right',j,k,v]
            else:
                res=local(q,rp,lp,B,'L')
                if res:
                    k,O=res;return (q,push(tuple(R),rp),(lp,(v,O),*L)),['left',j,k,v]
    return None

def family(typ):
    pre='111111'+P*2;mid=A+Q;end='111'
    if typ=='dec':
        init=(pre,(0,P),mid,(1,Q),P,(2,P),D+P,(3,P),end)
        goal=(pre+P*10,(0,P),mid+Q*2,(1,Q),'',(2,P),D+P*4,(3,P),end)
    elif typ=='zero':
        init=(pre,(0,P),mid,(1,Q),D+P,(3,P),end)
        goal=(pre+P*10,(0,P),mid+Q,(1,Q),E+P*4,(3,P),end)
    elif typ=='reset':
        init=(pre,(0,P),mid,(1,Q),E+P,(3,P),end)
        goal=(pre+P*10,(0,P),mid+Q*2,(1,Q),P,(3,P),D+P*3+end)
    else:raise ValueError(typ)
    return init,goal

def search(i,typ):
    global p
    p=parse(M[i]);local.cache_clear()
    w,goal=family(typ);z=(1,('',),w);start=z;ops=[];stages=0;last=None
    for k in range(100000):
        if k and z[0]==1 and z[1]==('',) and last!=z:
            stages+=1;last=z
            if norm(z[2])==norm(goal):
                assert stages==60
                print('SUCCESS',i,typ,stages,k,flush=True)
                Path(f'multipump{i}-{typ}.json').write_text(
                    json.dumps([i,typ,start,(1,('',),goal),ops],separators=(',',':')))
                return
            if stages>60:raise ValueError(('stage mismatch',i,typ,z,goal))
        res=do_sweep(z) if (len(z[1])>1 and len(z[1][0])<30 or len(z[2])>1 and len(z[2][0])<30) else None
        if res:
            z,op=res;ops.append(op);continue
        v=primitive(z)
        if v is None:raise ValueError(('opaque primitive',i,typ,k,stages,z))
        z=v;ops.append(['step'])
    raise ValueError(('search bound',i,typ))

if __name__=='__main__':
    for i in map(int,sys.argv[1:] or M):
        for typ in ['dec','zero','reset']:search(i,typ)
