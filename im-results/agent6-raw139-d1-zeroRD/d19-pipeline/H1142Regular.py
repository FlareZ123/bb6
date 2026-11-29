#!/usr/bin/env python3
"""Exact synchronous finite-word section relation for H1142.

Alphabet 0,1 ordinary tape bits; 2+2*q+b marks state q scanning b.
The finite interval must contain every visited cell. Arbitrary outer zero
padding converts this relation to the implicit-blank tape convention.
No nonhalting claim unless an invariant passes check_certificate.
"""
from collections import defaultdict
from itertools import product
import argparse
import json

A0,A1,B0,B1,C0,C1,D0,D1,E0,E1,F0,F1=range(2,14)
I=((0,0),(1,1))
def one(a,b): return ((a,b),)
def head(q): return ((0,q),(1,q+1))
def same(q): return ((q,q),(q+1,q+1))
def star(*tokens): return list(tokens)
def pattern(*parts): return [star(I),*parts,star(I)]

# Each pattern is a concatenation of pair-symbol sets (tuples) and
# starred sequences (lists). Identity context contains ordinary bits only.
STAGES=[
 [pattern(head(D0),one(C0,1))],
 [pattern(one(D0,1),head(E0)),
  pattern(one(D1,0),star(one(1,0)),one(0,1),head(E0))],
 [pattern(same(E0)),
  pattern(head(E0),star(one(1,0),one(0,1)),one(1,0),one(E0,1))],
 [pattern(one(E1,0),head(A0)),pattern(one(0,1),one(E0,C1))],
 [pattern(same(A0)),pattern(same(C0)),
  pattern(one(A0,0),star(one(1,0)),one(1,A0))],
 [pattern(same(C0)),pattern(one(A0,1),one(0,1),head(C0)),
  pattern(one(A1,0),one(0,1),head(C0)),pattern(one(A1,0),one(1,F1))],
 [pattern(one(C0,C0)),pattern(one(F1,F1)),
  pattern(one(0,C0),star(one(1,0)),one(C1,0))],
]

# DFA representation: list of sparse edge maps, set of finals; start 0.
def minimize(g,final):
    rev=[[] for _ in g]
    for i,d in enumerate(g):
        for j in d.values(): rev[j].append(i)
    live=set(final); todo=list(final)
    for j in todo:
        for i in rev[j]:
            if i not in live: live.add(i); todo.append(i)
    if 0 not in live: return [{}],set()
    order=[0]; ix={0:0}
    for i in order:
        for a,j in sorted(g[i].items()):
            if j in live and j not in ix: ix[j]=len(order); order.append(j)
    g=[{a:ix[j] for a,j in g[i].items() if j in ix} for i in order]
    final={ix[i] for i in final if i in ix}
    p=[int(i in final) for i in range(len(g))]
    while True:
        ids={}; q=[]
        for i,d in enumerate(g):
            sig=(p[i],tuple((a,p[j]) for a,j in sorted(d.items())))
            q.append(ids.setdefault(sig,len(ids)))
        if q==p: break
        p=q
    out=[{} for _ in range(max(p)+1)]
    for i,d in enumerate(g): out[p[i]]={a:p[j] for a,j in d.items()}
    return out,{p[i] for i in final}

def determinize(start,edges,accept):
    start=frozenset(start); states=[start]; ids={start:0}; g=[]; f=set()
    for i,S in enumerate(states):
        if any(accept(s) for s in S): f.add(i)
        nxt=defaultdict(set)
        for s in S:
            for a,t in edges(s): nxt[a].add(t)
        d={}
        for a,T in sorted(nxt.items()):
            U=frozenset(T)
            if U not in ids: ids[U]=len(states); states.append(U)
            d[a]=ids[U]
        g.append(d)
    return minimize(g,f)

def compile_stage(patterns):
    g=[[]]; eps=[[]]; finals=set()
    def new(): g.append([]); eps.append([]); return len(g)-1
    def add(s,t,tok): g[s].extend((a,t) for a in tok)
    for pat in patterns:
        s=new(); eps[0].append(s)
        for tok in pat:
            t=new()
            if isinstance(tok,list):
                eps[s].append(t); v=s
                for i,k in enumerate(tok):
                    w=s if i==len(tok)-1 else new(); add(v,w,k); v=w
            else: add(s,t,tok)
            s=t
        finals.add(s)
    closure=[]
    for s in range(len(g)):
        S={s}; todo=[s]
        for i in todo:
            for j in eps[i]:
                if j not in S: S.add(j); todo.append(j)
        closure.append(S)
    return determinize(closure[0],lambda s: ((a,u) for a,t in g[s] for u in closure[t]),finals.__contains__)

def compose(a,b):
    g,f=a; h,e=b
    def edges(st):
        s,t=st
        for (x,y),u in g[s].items():
            for (v,z),w in h[t].items():
                if y==v: yield (x,z),(u,w)
    return determinize([(0,0)],edges,lambda st: st[0] in f and st[1] in e)

def relation():
    a=compile_stage(STAGES[0])
    for p in STAGES[1:]: a=compose(a,compile_stage(p))
    return a

TABLE=[(1,1,1),(0,1,5),(1,1,2),(0,-1,4),(1,-1,3),(0,-1,2),
       (1,1,4),(0,1,3),(1,-1,1),(0,1,0),(1,1,2),None]
def primitive(w):
    tape=list(w); p=tape.index(C0); q=2; tape[p]=0
    while True:
        b=tape[p]; mv=TABLE[2*q+b]
        assert mv is not None
        v,d,q=mv; tape[p]=v; p+=d
        if not 0<=p<len(tape): return None
        b=tape[p]
        if (q,b) in ((2,0),(5,1)):
            tape[p]=2+2*q+b; return tuple(tape)

def outputs(R,w):
    g,f=R; paths=[(0,())]
    for a in w:
        paths=[(j,v+(b,)) for s,v in paths for (x,b),j in g[s].items() if x==a]
    return {v for s,v in paths if s in f}

def test(R,max_len):
    n=0
    for length in range(1,max_len+1):
        for bits in product((0,1),repeat=length-1):
            for h in range(length):
                w=bits[:h]+(C0,)+bits[h:]; v=primitive(w)
                assert outputs(R,w)==(set() if v is None else {v}),(w,v,outputs(R,w))
                n+=1
    return n

def invariant_nfa(a,complement=False):
    n=len(a['l0']); m=len(a['r0']); g=[defaultdict(list) for _ in range(n+m)]
    for i in range(n):
        for b in (0,1): g[i][b].append(a['l'+str(b)][i])
        for j in range(m):
            if bool(a['P'][i][j])!=complement: g[i][C0].append(n+j)
            if complement: g[i][F1].append(n+j)
    for j in range(m):
        for b in (0,1): g[n+a['r'+str(b)][j]][b].append(n+j)
    return g,n

def check_certificate(R,a):
    """Return None iff seed and closure verified, else a concrete witness pair.
    A certificate uses far-to-near left/right DFAs, zero-loop starts, and P.
    The product recognizes R intersect (I x complement(I))."""
    n=len(a['l0']); m=len(a['r0'])
    assert n>0 and m>0 and len(a['P'])==n and all(len(x)==m for x in a['P'])
    for side,k in [('l',n),('r',m)]:
        for b in (0,1):
            d=a[side+str(b)]; assert len(d)==k and all(type(x)==int and 0<=x<k for x in d)
    assert a['l0'][0]==a['r0'][0]==0
    assert a['P'][a['l1'][a['l1'][0]]][0]
    g,f=invariant_nfa(a); h,e=invariant_nfa(a,True); r,F=R
    states=[(0,0,0)]; ids={states[0]:0}; parent=[None]
    for i,(t,s,u) in enumerate(states):
        if t in F and s==f and u==e:
            x=[]; y=[]
            while parent[i] is not None: i,c,d=parent[i]; x.append(c); y.append(d)
            return tuple(x[::-1]),tuple(y[::-1])
        for (c,d),v in r[t].items():
            for s2 in g[s].get(c,()):
                for u2 in h[u].get(d,()):
                    z=(v,s2,u2)
                    if z not in ids: ids[z]=len(states); states.append(z); parent.append((i,c,d))
    return None

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--test',type=int,default=0); p.add_argument('--certificate'); p.add_argument('--json',action='store_true'); args=p.parse_args()
    R=relation(); print('relation states',len(R[0]),'edges',sum(map(len,R[0])),'finals',sorted(R[1]))
    if args.test: print('exhaustive finite words checked',test(R,args.test))
    if args.certificate:
        a=json.load(open(args.certificate)); bad=check_certificate(R,a); print('certificate counterexample:',bad)
        assert bad is None
    if args.json: print(json.dumps({'edges':[[[x,y,j] for (x,y),j in sorted(d.items())] for d in R[0]],'finals':sorted(R[1])}))
