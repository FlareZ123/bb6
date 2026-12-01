#!/usr/bin/env python3
"""Untrusted temporal-language search for H1142.

Usage: python h1142_temporal_search.py depth 10
       python h1142_temporal_search.py sample 10 2 25
The local proof interface is H1142TemporalLanguage.lean. A positive inclusion
result is a candidate, not a Lean certificate. A finite sample closure does
not imply membership of blankPre ++ blankLoop^n for arbitrary n.
"""
from collections import defaultdict
import sys

T = [(1,1,1),(0,1,5),(1,1,2),(0,-1,4),(1,-1,3),(0,-1,2),
     (1,1,4),(0,1,3),(1,-1,1),(0,1,0),(1,1,2),None]
S = "CDEDCACDEBCEBDBCCEBBEACACDEDCACDEADEDDBCCCDDDEDDBCCEBCCCDDDEDDBCCACDECDDCDEBCBCEBEDDBCCBDDBCCEBECBCEBC"
SEED = "10010101010101010101010101010101010101010101001010101010101010101010101010110110101011010101101101010101010101011011010101010110100101010010101010101010101010101010101"
M=36

def histories(rounds):
    tape=list(map(int,SEED)); q=2; h=[[] for _ in range(len(tape)+1)]
    for rd in range(rounds):
        for i in range(51):
            pos=0; h[0].append(q)
            for _ in range(10_000_000):
                if pos==len(tape): tape.append(0); h.append([])
                t=T[2*q+tape[pos]]
                if t is None: raise RuntimeError("fatal")
                tape[pos],d,q=t
                if pos==0 and d==-1:
                    if q!=ord(S[2*i])-65: raise RuntimeError("wrong return")
                    h[0].append(q); q=ord(S[2*i+1])-65; break
                edge=pos+(d==1)
                if edge==len(h): h.append([])
                h[edge].append(q); pos+=d
            else: raise RuntimeError("fuel exhausted")
    return [tuple(6*a+z for a,z in zip(w[::2],w[1::2]))
            for w in h[len(SEED):]]

def minimize(d,acc,root=0):
    c=list(map(int,acc))
    while True:
        ids={}; nc=[]
        for i,row in enumerate(d):
            sig=(c[i],)+tuple(c[x] for x in row)
            nc.append(ids.setdefault(sig,len(ids)))
        if len(ids)==len(set(c)): break
        c=nc
    e=[None]*len(ids); f=[False]*len(ids)
    for i,row in enumerate(d):
        e[nc[i]]=[nc[j] for j in row]; f[nc[i]]=acc[i]
    return e,f,nc[root]

def macros(d):
    """NFA transitions for one near pair; output via arbitrary far requests.
    State v = bit*n + far-DFA-state. -1 denotes a rejected far edge."""
    n=len(d); cache={}
    def trans(v,a):
        key=(v,a)
        if key in cache:return cache[key]
        seen={(v,a)}; todo=[(v,a)]; out=[set() for _ in range(6)]
        for s,q in todo:
            b,st=divmod(s,n); t=T[2*q+b]
            if t is None:continue
            _,dr,z=t
            if dr==-1:out[z].add((1-b)*n+st);continue
            for y in range(6):
                dst=d[st][6*z+y]
                if dst<0:continue
                t=((1-b)*n+dst,y)
                if t not in seen:seen.add(t);todo.append(t)
        ans=[sum(1<<j for j in x) for x in out]
        cache[key]=ans;return ans
    return trans

def advance(trans,ss,a,z):
    res=0
    while ss:
        bit=ss&-ss; ss-=bit
        res|=trans(bit.bit_length()-1,a)[z]
    return res

def preimage(d,acc,root,b0=0,limit=30000):
    """Exact existential one-cell preimage (determinize then minimize)."""
    n=len(d); trans=macros(d); start=1<<(b0*n+root)
    states=[start]; ids={start:0}; e=[]; f=[]
    mask=sum(1<<i for i in range(2*n) if acc[i%n])
    for ss in states:
        if len(states)>limit:raise RuntimeError("state cap")
        row=[]
        for x in range(M):
            a,z=divmod(x,6); dst=advance(trans,ss,a,z)
            if dst not in ids:ids[dst]=len(states);states.append(dst)
            row.append(ids[dst])
        e.append(row);f.append(bool(ss&mask))
    return minimize(e,f)

def gram_language(samples,k):
    edges=defaultdict(set)
    for w in samples:
        ctx=()
        for x in w:
            edges[ctx].add(x);ctx=(ctx+(x,))[-(k-1):] if k>1 else ()
    states=[()];ids={():0};d=[]
    for s in states:
        row=[-1]*M
        for x in sorted(edges[s]):
            t=(s+(x,))[-(k-1):] if k>1 else ()
            if t not in ids:ids[t]=len(states);states.append(t)
            row[x]=ids[t]
        d.append(row)
    return d

def inclusion(d,b0=0,limit=200000):
    """Check L(d) subset preimage_b0(L(d)) for prefix-closed partial DFA."""
    n=len(d); trans=macros(d);start=(0,1<<(b0*n))
    states=[start];ids={start:0};parents=[(-1,-1)]
    for i,(s,ss) in enumerate(states):
        if i>=limit:return "limit",i
        if not ss:
            w=[]
            while i:i,x=parents[i];w.append(x)
            return "counterexample",tuple(reversed(w))
        for x,t in enumerate(d[s]):
            if t<0:continue
            a,z=divmod(x,6);p=(t,advance(trans,ss,a,z))
            if p not in ids:ids[p]=len(states);states.append(p);parents.append((i,x))
    return "closed",len(states)

def pretty(w):
    return "".join(chr(x//6+65)+chr(x%6+65) for x in w)

if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="depth":
        d,f,r=[[0]*M],[True],0
        for k in range(int(sys.argv[2])):
            d,f,r=preimage(d,f,r)
            print(k+1,len(d),sum(f),flush=True)
    else:
        rounds,lo,hi=map(int,sys.argv[2:5]) if len(sys.argv)>4 else (10,2,25)
        samples=histories(rounds)
        for k in range(lo,hi+1):
            d=gram_language(samples,k);r,w=inclusion(d)
            print(k,len(d),r,pretty(w) if r=="counterexample" else w,flush=True)
