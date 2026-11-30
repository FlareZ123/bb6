#!/usr/bin/env python3
"""Reproduce the pumped-prefix certificate for Raw44 leaf 73.
Discovery only; use check_crossing.py for the independent proof obligations."""
import json
from collections import defaultdict
from pathlib import Path

TABLE="1RB1RE_1RC0LB_0RD0RA_1LD1LB_---1RF_0RC1RB"
P="00111001"
def collect(steps=2_000_000):
    t=TABLE.replace("_","")
    moves=[None if s=="---" else (int(s[0]),1 if s[1]=="R" else -1,ord(s[2])-65) for s in (t[i:i+3] for i in range(0,36,3))]
    q=h=lo=0; tape=set(); before=set(); history=defaultdict(list)
    E=[set() for _ in range(3)]; S=[set() for _ in range(3)]; roots=[]; n=-1
    for step in range(steps):
        if h<lo:
            assert h==lo-1 and q==1
            if n>=0:
                assert history[lo-1]==[1]
                history[lo-1].insert(0,1)
                end=max(max(before,default=lo),max(tape,default=lo),max(history)+1)
                for j in range(lo,end+1):
                    E[n%3].add((tuple(history[j-1]),int(j in before),int(j in tape),tuple(history[j])))
            n+=1;lo=h;before=tape.copy();history=defaultdict(list)
            w=tuple(int(j in tape) for j in range(h,max(tape,default=h)+1))
            S[n%3].add(w)
            if n<3:roots.append((step,w))
        mv=moves[2*q+(h in tape)]
        assert mv is not None
        b,d,q=mv
        if b:tape.add(h)
        else:tape.discard(h)
        history[min(h,h+d)].append(q);h+=d
    for e in E:e.add(((),0,0,()))
    return E,S,roots

def minimize(D,A):
    n=len(D);A=set(A);D=[[n if x<0 else x for x in r] for r in D]+[[n,n]]
    C=[int(i in A) for i in range(n+1)]
    while True:
        keys={};c=[keys.setdefault((C[i],C[r[0]],C[r[1]]),len(keys)) for i,r in enumerate(D)]
        if len(keys)==len(set(C)):C=c;break
        C=c
    rep={v:i for i,v in enumerate(C)};sink=C[n];order=[C[0]];new={C[0]:0};rows=[];acc=[]
    for v in order:
        i=rep[v];row=[]
        if i in A:acc.append(new[v])
        for j in D[i]:
            w=C[j]
            if w==sink:row.append(-1);continue
            if w not in new:new[w]=len(order);order.append(w)
            row.append(new[w])
        rows.append(row)
    return rows,acc

def determinize(start,edges,accept):
    Q=[frozenset(start)];idx={Q[0]:0};D=[];A=[]
    for S in Q:
        if any(accept(s) for s in S):A.append(idx[S])
        es=[set(),set()]
        for s in S:
            for b,t in edges(s):es[b].add(t)
        row=[]
        for e in es:
            if not e:row.append(-1);continue
            X=frozenset(e)
            if X not in idx:idx[X]=len(Q);Q.append(X)
            row.append(idx[X])
        D.append(row)
    return minimize(D,A)

def pump_lang(words):
    tails=set();finite=set()
    for w in words:
        s="".join(map(str,w));k=0
        while s.startswith(P):s=s[len(P):];k+=1
        if k>=3:tails.add(s)
        else:finite.add(P*k+s)
    assert (len(tails),len(finite))==(38,5)
    E=[defaultdict(set)];acc=set()
    def new():E.append(defaultdict(set));return len(E)-1
    def insert(s,w):
        for b in map(int,w):
            if not E[s][b]:E[s][b].add(new())
            s=next(iter(E[s][b]))
        return s
    for w in sorted(finite):acc.add(insert(0,w.rstrip("0")))
    start=new();v=insert(start,P*3);u=v
    for b in map(int,P[:-1]):
        j=new();E[u][b].add(j);u=j
    E[u][int(P[-1])].add(v)
    root=new()
    for w in sorted(tails):acc.add(insert(root,w.rstrip("0")))
    for b in (0,1):E[v][b].update(E[root][b])
    if root in acc:acc.add(v)
    sink=new();E[sink][0].add(sink)
    for s in acc:E[s][0].add(sink)
    acc.add(sink)
    return determinize([0,start],lambda s:((b,t) for b,ts in E[s].items() for t in ts),lambda s:s in acc)

def image(L,raw):
    D,A=L;A=set(A);E=defaultdict(list)
    for l,b,c,r in raw:E[l].append((b,c,r))
    start=(None,None)
    def edges(s):
        if s==start:return [(0,(0,(1,1)))]
        q,h=s
        return [(c,(D[q][b],r)) for b,c,r in E[h] if D[q][b]>=0]
    return determinize([start],edges,lambda s:s[0] in A and s[1]==())

def main():
    E,S,roots=collect()
    L=[pump_lang(S[0])]
    for i in range(2):L.append(image(L[-1],E[i]))
    cert={"id":73,"table":TABLE,"period":3,"roots":roots,
          "parameters":["pump",P,3,0],"languages":[[d,sorted(a)] for d,a in L],
          "edges":[sorted(e) for e in E]}
    path=Path("cross-73-reproduced.json")
    path.write_text(json.dumps(cert,separators=(",",":"))+"\n")
    from check_crossing import verify
    verify(cert)
if __name__=="__main__":main()
