"""Exact odd-domain round relation and backward unsafe languages.
Uses the source-faithful phase transducers; no finite tape-width cutoff.
Run: python phase_relative.py --depth 3
"""
from phase_transducer import DFA,NFA,ALPH,I,union,saturate,hazard_language,encode
from phase_sync import PAIRS,build_round
import argparse,json

def valid():
    # [01]* # 1 [01]*
    return DFA([[0,0,1],[3,2,3],[2,2,3],[3,3,3]],[False,False,True,False])

def intersection(a,b):
    ss=[];ids={};delta=[];acc=[]
    def add(x):
        if x not in ids: ids[x]=len(ss);ss.append(x)
        return ids[x]
    add((a.start,b.start))
    for u,v in ss:
        acc.append(a.accept[u] and b.accept[v])
        delta.append([add(x) for x in zip(a.delta[u],b.delta[v])])
    return DFA(delta,acc).minimize()

def restrict(c,a,b):
    ss=[];ids={};delta=[];acc=[]
    def add(x):
        if x not in ids: ids[x]=len(ss);ss.append(x)
        return ids[x]
    add((c.start,a.start,b.start))
    for q,u,v in ss:
        acc.append(c.accept[q] and a.accept[u] and b.accept[v])
        delta.append([add((c.delta[q][k],a.delta[u][I[x]],b.delta[v][I[y]]))
                      for k,(x,y) in enumerate(PAIRS)])
    return DFA(delta,acc).minimize()

def pre_sync(c,d,limit=500000):
    """Project input from the synchronous product C x D(output)."""
    n=NFA();ids={};todo=[];cl=c.live();dl=d.live()
    def add(x):
        if x not in ids:
            q,r=x;ids[x]=n.node(c.accept[q] and d.accept[r]);todo.append(x)
        return ids[x]
    root=add((c.start,d.start))
    for q,r in todo:
        u=ids[q,r]
        for k,(a,b) in enumerate(PAIRS):
            v=c.delta[q][k];s=d.delta[r][I[b]]
            if cl[v] and dl[s]: n.edge(u,add((v,s)),a)
    return saturate(n.determinize([root],limit),limit)

def setup():
    _,_,C=build_round(); V=valid()
    return restrict(C,V,V),intersection(hazard_language(),V)

def backward(c,h,depth=3,limit=500000):
    u=h
    for i in range(depth+1):
        print(json.dumps(dict(rounds=i,states=len(u.delta),seed_unsafe=u.has(encode(0,127)))),flush=True)
        if i<depth: u=union(h,pre_sync(c,u,limit),limit)
    return u

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--depth',type=int,default=3);p.add_argument('--limit',type=int,default=500000)
    a=p.parse_args(); c,h=setup();print(json.dumps(dict(round_states=len(c.delta),hazard_states=len(h.delta))))
    backward(c,h,a.depth,a.limit)
