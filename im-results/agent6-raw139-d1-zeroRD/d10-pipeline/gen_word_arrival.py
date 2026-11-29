#!/usr/bin/env python3
"""Emit exact packed first-hole certificates with periodic directed word sweeps.
Untrusted discovery: every action, its cost, and its boundary are kernel-checked.
Usage: gen_word_arrival.py OUTPUT NS ID N SLOT B TABLE
"""
import sys
from pathlib import Path

def step(p,z):
    q,l,r,h=z;v=p[2*q+l%2];assert v<24,(q,l%2,h)
    w=v//2%2
    return (v//4,r%2+2*(w+2*(l//2)),r//2,h+1) if v%2 else (v//4,l//2,w+2*r,h-1)

def frame(d,q,s,o,h):
    return (q,2*o+s%2,s//2,h) if d else (q,s,o,h)

def halves(d,z):
    q,l,r,h=z
    return (2*r+l%2,l//2) if d else (l,r)

def rep(k,a,n,s):
    m=1<<k;power=1<<(k*n)
    return power*s+(power-1)//(m-1)*a

def find(p,z,cap,max_width=24):
    q,l,r,h=z;v=p[2*q+l%2];assert v<24
    d=v%2;s,o=halves(d,z);t=q;out=0;best=None
    for k in range(1,min(max_width,cap)+1):
        v=p[2*t+((s>>(k-1))&1)]
        if v>=24 or v%2!=d:break
        t=v//4;out=2*out+v//2%2
        if t!=q:continue
        a=s&((1<<k)-1);delta=s^(s>>k)
        n=min(cap//k,1+((delta&-delta).bit_length()-1)//k) if delta else cap//k
        if n<2 or n*k<4 or (best and n*k<=best[1]):continue
        u=s>>(n*k)
        assert rep(k,a,n,u)==s
        best=(f'.block {str(bool(d)).lower()} {k} {a} {n}',k*n,frame(d,q,u,rep(k,out,n,o),h+(k*n if d else -k*n)))
    return best or ('.raw 1',1,step(p,z))

def lit(z):
    q,l,r,h=z;return f'⟨⟨{q},{hex(l)},{hex(r)}⟩,({h})⟩'

def actions_for(p,z,N):
    t=0;actions=[];pending=0
    while t<N:
        a,n,u=find(p,z,N-t)
        if a=='.raw 1':
            pending+=1
            if pending==64:actions.append((f'.raw {pending}',pending,u));pending=0
        else:
            if pending:actions.append((f'.raw {pending}',pending,z));pending=0
            actions.append((a,n,u))
        z=u;t+=n
    if pending:actions.append((f'.raw {pending}',pending,z))
    return actions,z

def generate(out,ns,i,N,slot,B,p):
    assert p.count(24)==1 and p[slot]==24 and N+6<=B
    packed=sum(v<<(5*j) for j,v in enumerate(p));actions,z=actions_for(p,(0,0,0,0),N)
    assert z[0]*2+z[1]%2==slot
    print(ns,i,'raw steps',N,'actions',len(actions),'raw',sum(n for a,n,_ in actions if a.startswith('.raw')),'end',z[0],z[1]%2,z[3],flush=True)
    lines=['import D1WordSweep','set_option maxHeartbeats 0','set_option maxRecDepth 100000',
    'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent31ThreeHole',
    'open BB6.Agent6D1Direct BB6.Agent6D1DirectTraceCycle BB6.Agent6D1PackedTable BB6.Agent6D1PackedTree',
    'open BB6.Agent6NormalizedPrefix BB6.Agent3PackedCycle BB6.Agent6D1TreeTools BB6.Agent10ZipAudit',
    'open BB6.Agent6D1WordSweep',f'namespace {ns}.H{i}',f'def ctr : PartialMachine := FAR.fromCodes {p}',f'def packed : Nat := {packed}']
    t=0;prev='startH';proof=None
    for j in range(0,len(actions),16):
        group=actions[j:j+16];n=sum(x[1] for x in group);old=t;t+=n;c=f'c{t}';a=f'acts{t}';r=f'r{t}'
        lines += [f'def {c} : H := {lit(group[-1][2])}',f'def {a} : List Action := ['+', '.join(x[0] for x in group)+']',f'theorem {r} : runD packed {n} {prev} = some {c} :=',f'  eval_sound packed {a} {prev} {c} (by decide +kernel)']
        if proof:
            acc=f'a{t}';lines += [f'theorem {acc} : runD packed {t} startH = some {c} := @join packed {old} {n} startH {prev} {c} {proof} {r}'];proof=acc
        else:proof=r
        prev=c
    sb=f'({slot//2},{str(bool(slot%2)).lower()})'
    lines += [f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  last_cover {B} {p} packed 6 {N} {sb} {prev} (by decide) (by decide) (by decide) (by decide) {proof} (by decide +kernel)', '#print axioms cover',f'end {ns}.H{i}']
    if ns=='D10C0' and i==283:
        lines[-1:-1] = [f'theorem sharp : Cover (WeightedBound {N+1}) ctr :=',f'  last_cover {N+1} {p} packed 6 {N} {sb} {prev} (by decide) (by decide) (by decide) (by decide) {proof} (by decide +kernel)', '#print axioms sharp']
    Path(out).write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    out,ns,i,N,s,B,table=sys.argv[1:];generate(out,ns,int(i),int(N),int(s),int(B),list(map(int,table.split(','))))
