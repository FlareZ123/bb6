#!/usr/bin/env python3
"""Finite pushdown safety certificate for D116 A1-gap-stack.
No machine simulation, no bounded stack length. See A1GapStack.md.
"""
from itertools import product

def rules():
    G=list(product(range(2,5),repeat=3))
    P=[]
    def add(p,x,q,a): P.append((p,x,q,a))
    def dec(a): return (3,4) if a==4 else (a-1,)
    for g in G:
        if g[0]==2:
            j=next((i for i,a in enumerate(g) if a>2),3)
            if j<3:
                for a in dec(g[j]):
                    for ext in product(range(2,5),repeat=j):
                        h=(a,)+g[j+1:]+ext
                        p='011'+'0'*(3*j-2)+'1'
                        add(g,'0',h,p); add(g,'$',h,p+'$')
            else:
                aux=('pushmore',g)
                p='0'*7+'1'
                add(g,'0',aux,p); add(g,'$',aux,p+'$')
                add(aux,'0',aux,'0000')
                for h in G: add(aux,'0',h,'0110')
        else:
            for a in dec(g[0]):
                h=(a,)+g[1:-1]
                add(g,'0',('pop',2,h),'')
                add(g,'$',(2,)+h,'$')
        add(g,'1',('one',g),'')
        add(('one',g),'0',('zero',g),'')
        add(('one',g),'$',g,'010$')
        add(('zero',g),'$',g,'010$')
        add(('zero',g),'0',g,'010')
        add(('zero',g),'1','bad','1')
        if g[0]==2:
            for a in range(2,5):
                add(('one',g),'1',g[1:]+(a,),'11000')
        else:
            for a in dec(g[0]):
                add(('one',g),'1',(a,)+g[1:],'011')
    for h in product(range(2,5),repeat=2):
        for a in range(2,5):
            p=('pop',a,h)
            add(p,'1',('pop',min(a+1,4),h),'')
            add(p,'0',(a,)+h,'')
            add(p,'$',(a,)+h,'$')
    return P,G

def certificate(P):
    S={p for p,x,q,w in P}|{q for p,x,q,w in P}|{'acc'}
    E={p:{a:set() for a in '01$'} for p in S}
    for a in '01$':
        E['bad'][a].add('acc')
        E['acc'][a].add('acc')
    F={'bad','acc'}
    def walk(p,w):
        curr={p}
        for a in w:
            curr={v for u in curr for v in E[u][a]}
        return curr
    rounds=0
    while True:
        new=0
        for p,a,q,w in P:
            d=walk(q,w)-E[p][a]
            new+=len(d)
            E[p][a].update(d)
        rounds+=1
        if not new: break
    # Independent finite certificate conditions (not a bounded execution test).
    assert all(walk(q,w)<=E[p][a] for p,a,q,w in P)
    assert 'bad' in F and all('acc' in E['bad'][a] and 'acc' in E['acc'][a] for a in '01$')
    assert not (walk((2,3,4),'$')&F)
    return E,F,rounds

if __name__=='__main__':
    P,G=rules()
    E,F,rounds=certificate(P)
    print("controls",len(E),"rules",len(P),"edges",sum(len(v) for row in E.values() for v in row.values()),"rounds",rounds)
    print("all predecessor closure conditions verified; initial stack rejected")
