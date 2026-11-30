#!/usr/bin/env python3
"""Build explicit finite relations for RegularCert from a phase-DFA JSON.
The input format is [L,R] as output by ice.py; no claimed witness yet.
This is an independent finite-closure computation, not a Lean proof.
"""
import json,sys
from backward import VALID,IDX
from itertools import product

def rules():
    fixed=[(True,x,y,'','','','') for x,y in [
        ('E01','10E'),('E0000','1E101'),('E0010','11E01'),('E0011','E1010'),
        ('E100','E101'),('E110','1E01'),('0E111','E0010'),('1E111','E1010')]]
    fixed.append((False,'E111','E0010','','','',''))
    F=[(True,'10','E11'),(False,'','E01'),(True,'0101','E0010'),(True,'1101','E1010'),(False,'101','E0010')]
    C=[(True,'010','E001'),(True,'110','E101'),(False,'10','E001'),(True,'101','E111'),(False,'1','E011')]
    return fixed+[(a,x,y,'11','10','E101','101') for a,x,y in F]+[(a,x,y,'11','01','E0001','0101') for a,x,y in C]

def closure(seeds,nexts):
    todo=list(seeds);seen=set(todo)
    for v in todo:
        for w in nexts(v):
            if w not in seen:seen.add(w);todo.append(w)
    return seen

def build(D):
    L,R=D; nl,nr=len(L),len(R); bad=nl; N=nl+nr; Q=range(N)
    assert nl>0 and nr>0
    assert all(len(row)==3 and all(0<=i<nl for i in row[:2]) and 0<=row[2]<nr for row in L)
    assert all(len(row)==2 and all(0<=i<nr for i in row) for row in R)
    def step(p,c):
        a=IDX[c]
        if p<nl:return L[p][a]+(nl if a==2 else 0)
        if a==2:return bad  # totalize unused second E transition
        return nl+R[p-nl][a]
    def read(p,w):
        for c in w:p=step(p,c)
        return p
    def grammar(g,w):
        for c in w:g=VALID[g][IDX[c]]
        return g
    assert step(bad,'0')==step(bad,'1')==bad
    # Greatest bit-step-closed relation satisfying incFinal.
    inc={(p,q) for p,q in product(Q,Q) if q!=bad or p==bad}
    while True:
        nxt={(p,q) for p,q in inc if all((step(p,b),step(q,b)) in inc for b in '01')}
        if nxt==inc:break
        inc=nxt
    pre=closure([(0,0)],lambda v:[(grammar(v[0],b),step(v[1],b)) for b in '01'])
    cycles=[]
    for i,(anyleft,x,y,xl,yl,xf,yf) in enumerate(rules()):
        seeds=pre if anyleft else {(0,0)}
        seed={(grammar(g,x),read(p,x),read(p,y)) for g,p in seeds}
        cy=closure(seed,lambda v:[(grammar(v[0],xl),read(v[1],xl),read(v[2],yl))])
        for g,p,q in cy:
            if grammar(g,xf)==3:
                assert (read(p,xf),read(q,yf)) in inc,('cycleExit',i,g,p,q)
        cycles.append(sorted(cy))
    pure=closure([(0,0)],lambda v:[(1-v[0],step(v[1],'1'))])
    for b,p in pure:assert read(p,'E101' if b else 'E0001')==bad,('hazard',b,p)
    zero=closure([read(0,'E101')],lambda p:[step(p,'0')])
    assert bad not in zero,('root',zero)
    return {'step':[[step(p,c) for c in '01E'] for p in Q],'start':0,'badState':bad,
            'inc':sorted(inc),'pre':sorted(pre),'cycles':cycles,'pure':sorted(pure),'zeroSafe':sorted(zero)}

if __name__=='__main__':
    D=json.load(open(sys.argv[1])); cert=build(D)
    with open(sys.argv[2] if len(sys.argv)>2 else 'finite-cert.json','w') as f:json.dump(cert,f)
    print('FINITE CONDITIONS PASS (not yet Lean checked)',{k:len(v) for k,v in cert.items() if isinstance(v,list)})
