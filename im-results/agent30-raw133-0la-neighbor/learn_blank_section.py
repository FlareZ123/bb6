#!/usr/bin/env python3
"""Learn a blank-padded, correlated A0 return-language invariant.
Discovery is untrusted. Output is a finite DFA, complete prefix tree with
exact run costs, and sparse language inclusion pairs suitable for
CorrelatedBlankCore.lean. No sampled trajectory is itself a proof.

Example:
 python learn_blank_section.py 1RB0LF1RC---0RD0RB1LE0RE0LA0RE0LC0LF \
   --also 1RB0LF1RC---0RD0RB1LE0RE0LA1LC0LC0LF --k 24 --steps 300000 --out cert.json
"""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path

def parse(table):
    assert len(table)==36
    a=[table[i:i+3] for i in range(0,36,3)]
    assert all(t=="---" or (t[0] in "01" and t[1] in "LR" and t[2] in "ABCDEF") for t in a)
    return a

def trajectory(a, limit):
    q=0
    l=r=""
    for _ in range(limit):
        b=l[0] if l else "0"
        if q==0 and b=="0":
            yield l.rstrip("0") or "0",r.rstrip("0")
        w,d,s=a[2*q+int(b)]
        if w=="-":
            raise ValueError("trajectory reaches an unassigned transition")
        q=ord(s)-65
        if d=="R":
            l=(r[0] if r else "0")+w+l[1:]
            r=r[1:]
        else:
            l=l[1:]
            r=w+r

def windows(w,k):
    return {w[i:i+k] for i in range(len(w)-k+1)}

def word(l,r):
    assert l and l[0]=="0"
    return l[1:][::-1]+"#"+r

class Gram:
    def __init__(self,k,grams):
        self.k,self.grams=k,grams
        self.start="0"*(k-1)
        self.paths={self.start:""}
        queue=deque([self.start])
        while queue:
            s=queue.popleft()
            for b in "01":
                z=self.step(s,b)
                if z is not None and z not in self.paths:
                    self.paths[z]=self.paths[s]+b
                    queue.append(z)
        rev=defaultdict(list)
        for x in sorted(grams):
            if x[-1] in "01":
                rev[x[1:]].append((x[:-1],x[-1]))
        states={x[:-1] for x in grams}|{x[1:] for x in grams}
        self.ends={s for s in states if self.run(s,self.start)==self.start}
        self.tails={s:"" for s in sorted(self.ends)}
        queue=deque(self.tails)
        while queue:
            s=queue.popleft()
            for z,b in rev[s]:
                if z not in self.tails:
                    self.tails[z]=b+self.tails[s]
                    queue.append(z)
        self.cache={}
    def step(self,s,b):
        if s is None:
            return None
        w=s+b
        return w[1:] if w in self.grams else None
    def run(self,s,w):
        for b in w:
            s=self.step(s,b)
            if s is None:
                break
        return s
    def witness(self,l,r):
        if not l or l[0]!="0":
            return None
        src=word(l,r)
        for q,p in self.paths.items():
            x=self.run(q,src)
            if x in self.tails:
                return self.start+p+src+self.tails[x]
        return None
    def inclusion(self,x,y):
        key=x,y
        if key in self.cache:
            return self.cache[key]
        seen={key}
        queue=deque([(x,y,"")])
        while queue:
            a,b,w=queue.popleft()
            if a in self.ends and b not in self.ends:
                self.cache[key]=w
                return w
            for c in "01":
                z,v=self.step(a,c),self.step(b,c)
                if z in self.tails and (z,v) not in seen:
                    seen.add((z,v))
                    queue.append((z,v,w+c))
        self.cache[key]=None
        return None
    def counterexample(self,l,r,lf,rf):
        src,dst=word(l,r),word(lf,rf)
        for q,p in self.paths.items():
            x=self.run(q,src)
            if x not in self.tails:
                continue
            y=self.run(q,dst)
            w=self.inclusion(x,y)
            if w is not None:
                return self.start+p+dst+w
        return None

def prefix_tree(a,g,cap,depth):
    def rec(l,r,t,q,h,n):
        if not g.witness(l,r):
            return ["leaf",l,r,"","",0,False]
        if len(l)+len(r)>depth or n>=cap:
            raise ValueError(("live prefix exceeds search cap",l,r,n))
        if h not in t:
            left=h<=0
            return ["left" if left else "right",*[
                rec(l+b if left else l,r if left else r+b,t|{h:b},q,h,n)
                for b in "01"]]
        if q==0 and t[h]=="0" and n:
            lf="".join(t[i] for i in range(h,-len(l),-1))
            rf="".join(t[i] for i in range(h+1,len(r)+1))
            return ["leaf",l,r,lf,rf,n,True]
        w,d,s=a[2*q+int(t[h])]
        if w=="-":
            raise ValueError(("live prefix reaches a hole",l,r,n))
        return rec(l,r,t|{h:w},ord(s)-65,h+(1 if d=="R" else -1),n+1)
    return ["left",rec("0","",{0:"0"},0,0,0),["leaf","1","","","",0,False]]

def leaves(tree):
    if tree[0]=="leaf":
        yield tree[1:]
    else:
        yield from leaves(tree[1])
        yield from leaves(tree[2])

def learn(a,k,steps,iters,cap,depth):
    pad="0"*(k-1)
    grams={"0"*k}
    for l,r in trajectory(a,steps):
        grams.update(windows(pad+word(l,r)+pad,k))
    for it in range(iters):
        g=Gram(k,grams)
        tree=prefix_tree(a,g,cap,depth)
        extra=set()
        for l,r,lf,rf,_,safe in leaves(tree):
            if safe:
                w=g.counterexample(l,r,lf,rf)
                if w is not None:
                    extra.update(windows(w+pad,k))
        print("iteration",it,"grams",len(grams),"new",len(extra-grams),flush=True)
        if not extra:
            return g,tree
        if extra<=grams:
            raise ValueError("counterexample widening made no progress")
        grams.update(extra)
    raise ValueError("iteration limit")

def minimize(g):
    # First build the reachable automaton including the rejecting sink.
    states=[g.start]
    idx={g.start:0}
    T=[]
    for s in states:
        row=[]
        for b in "01#":
            x=g.step(s,b)
            if x not in idx:
                idx[x]=len(states)
                states.append(x)
            row.append(idx[x])
        T.append(row)
    part=[int(s in g.ends) for s in states]
    while True:
        groups={}
        nxt=[]
        for i,row in enumerate(T):
            key=(part[i],*(part[x] for x in row))
            nxt.append(groups.setdefault(key,len(groups)))
        if len(groups)==len(set(part)):
            part=nxt
            break
        part=nxt
    n=max(part)+1
    R=[None]*n
    accept=[False]*n
    for i,row in enumerate(T):
        R[part[i]]=[part[x] for x in row]
        accept[part[i]]=states[i] in g.ends
    sink=part[idx[None]]
    assert part[0]==0
    # A1 marker is always rejected; .stop takes an accepting suffix state
    # to the unique final state.
    return [r+[sink,n if a else sink] for r,a in zip(R,accept)]+[[sink]*5],n

def sparse_certificate(T,final,tree):
    pre={0}
    Q=[0]
    for q in Q:
        for x in T[q][:2]:
            if x not in pre:
                pre.add(x)
                Q.append(x)
    terminal={q for q,row in enumerate(T) if row[4]==final}
    alive=set(terminal)
    while True:
        old=len(alive)
        alive.update(q for q,row in enumerate(T) if any(x in alive for x in row[:2]))
        if len(alive)==old:
            break
    dead=set(range(len(T)))-alive
    def run(q,l,r):
        w=l[1:][::-1]+("a" if l[0]=="0" else "b")+r
        for b in w:
            q=T[q]["01ab".index(b)]
        return q
    pairs=set()
    todo=[]
    def add(x,y):
        if x not in dead and x!=y and (x,y) not in pairs:
            pairs.add((x,y))
            todo.append((x,y))
    for l,r,lf,rf,_,safe in leaves(tree):
        for q in pre:
            x=run(q,l,r)
            if x in dead:
                continue
            assert safe and lf
            add(x,run(q,lf,rf))
    for x,y in todo:
        assert x not in terminal or y in terminal
        for b in (0,1):
            add(T[x][b],T[y][b])
    assert T[0][0]==0 and all(T[q][0] in terminal for q in terminal)
    assert run(0,"0","") in terminal
    return sorted(pre),sorted(dead),sorted(pairs)

def exact_prefix(a,l,r,cap):
    t={-i:c for i,c in enumerate(l)}|{i+1:c for i,c in enumerate(r)}
    q=h=0
    for n in range(1,cap+1):
        if h not in t:
            return None
        w,d,s=a[2*q+int(t[h])]
        if w=="-":
            return None
        t[h]=w
        h+=1 if d=="R" else -1
        q=ord(s)-65
        if q==0 and t.get(h)=="0":
            return "".join(t[i] for i in range(h,-len(l),-1)),"".join(t[i] for i in range(h+1,len(r)+1)),n
    return None

def retime(a,tree,cap):
    if tree[0]!="leaf":
        return [tree[0],*(retime(a,x,cap) for x in tree[1:])]
    _,l,r,lf,rf,n,safe=tree
    if not safe:
        return tree
    out=exact_prefix(a,l,r,cap)
    if out is None or out[:2]!=(lf,rf):
        raise ValueError(("different return map",l,r,out))
    return ["leaf",l,r,lf,rf,out[2],True]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table")
    p.add_argument("--also",action="append",default=[])
    p.add_argument("--k",type=int,default=24)
    p.add_argument("--steps",type=int,default=300000)
    p.add_argument("--iters",type=int,default=100)
    p.add_argument("--cap",type=int,default=150)
    p.add_argument("--depth",type=int,default=45)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    g,tree=learn(parse(a.table),a.k,a.steps,a.iters,a.cap,a.depth)
    T,final=minimize(g)
    pre,dead,pairs=sparse_certificate(T,final,tree)
    trees=[tree]+[retime(parse(t),tree,a.cap) for t in a.also]
    print("states",len(T),"pre",len(pre),"dead",len(dead),"pairs",len(pairs),"leaves",sum(1 for _ in leaves(tree)))
    a.out.write_text(json.dumps({"tables":[a.table]+a.also,"k":a.k,"grams":sorted(g.grams),"transition":T,"accept":final,"pre":pre,"dead":dead,"pairs":pairs,"trees":trees},indent=2)+"\n")

if __name__=="__main__":
    main()
