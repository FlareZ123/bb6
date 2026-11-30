#!/usr/bin/env python3
"""Overapproximate the exact bad language by deterministic congruence merging.

Unlike fixed suffix-depth widening, a proposed merge is rejected if it would
identify any accepted state with an authentic safe sample endpoint (including
all zero-padding continuations). A merge overapproximates the entire original
DFA language, not only the samples. A candidate is returned ONLY after exact
unbounded rational-transducer preimage inclusion and the independent finite
certificate check; the samples are merely heuristic search guidance.
"""
import argparse, json, pathlib, time
from backward import A,IDX,bad0,step,transducer,minimize
from finite_cert import build

def macro(l,r):
    r=r.ljust(4,"0")
    if r.startswith("01"):return "01"+l,r[2:]
    if r.startswith("0000"):return "1"+l,"101"+r[4:]
    if r.startswith("0010"):return "11"+l,"01"+r[4:]
    if r.startswith("0011"):return l,"1010"+r[4:]
    if r.startswith("100"):return l,"101"+r[3:]
    if r.startswith("110"):return "1"+l,"01"+r[3:]
    if r.startswith("111"):return l[1:],(l[:1] or "0")+"010"+r[3:]
    f=r.startswith("101")
    s=r if f else "0101"+r[4:]
    i=0
    while i<len(l) and l[i]=="1":
        s=("0" if f else "1")+s;f=not f;i+=1
    l=l[i+1:]
    if f:return l[1:],(l[:1] or "0")+"1"+s
    if not l.startswith("1"):return None
    l=l[1:]
    return l[1:],(l[:1] or "0")+"01"+s

def sample_words(n):
    l,r="","101"
    words=[]
    for i in range(n):
        r=r.rstrip("0")
        words.append(l[::-1]+"E"+r)
        t=macro(l,r)
        if t is None:raise RuntimeError(("authentic macro hazard",i,l,r))
        l,r=t
    return words

def read(d,q,w):
    for c in w:q=d[q][IDX[c]]
    return q

def rejection_flags(d,final,words):
    flags=[int(i in final) for i in range(len(d))]
    for i,w in enumerate(words):
        q=read(d,0,w)
        while flags[q]!=2:
            if flags[q]==1:return None,(i,w)
            flags[q]=2
            q=d[q][0]
    return flags,None

def quotient(d,final,words,order):
    flags,conflict=rejection_flags(d,final,words)
    if flags is None:return None,conflict
    n=len(d)
    parent=list(range(n)); size=[1]*n
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    def try_merge(a,b):
        pending=[(a,b)]; undo=[]
        for a,b in pending:
            i,j=root(a),root(b)
            if i==j:continue
            if flags[i]|flags[j]==3:
                for i,j,oldsz,oldflag in reversed(undo):
                    parent[j]=j;size[i]=oldsz;flags[i]=oldflag
                return False
            if size[i]<size[j]:i,j=j,i
            undo.append((i,j,size[i],flags[i]))
            parent[j]=i;size[i]+=size[j];flags[i]|=flags[j]
            pending.extend(zip(d[i],d[j]))
        return True
    indices=list(range(n))
    if order=="positive":indices.sort(key=lambda i:(-flags[i],i))
    elif order=="negative":indices.sort(key=lambda i:(flags[i],i))
    elif order=="reverse":indices.reverse()
    reds=[]
    for i in indices:
        for j in reds:
            if root(i)==root(j) or try_merge(i,j):break
        else:reds.append(i)
    # Congruence proof obligation: every old transition maps to the
    # same quotient transition as that of its equivalence-class root.
    for i,row in enumerate(d):
        assert [root(x) for x in row]==[root(x) for x in d[root(i)]]
        assert i not in final or flags[root(i)]&1
    q=[root(0)];ids={q[0]:0};D=[];F=set()
    for i in q:
        if flags[i]&1:F.add(len(D))
        row=[]
        for j in d[i]:
            j=root(j)
            if j not in ids:ids[j]=len(q);q.append(j)
            row.append(ids[j])
        D.append(tuple(row))
    D,F=minimize(D,F)
    assert rejection_flags(D,F,words)[0] is not None
    return (D,F),None

def inclusion(d,f,e,g):
    """Exact product BFS: L(d,f) subseteq L(e,g), not sample-based."""
    q=[(0,0)];seen=set(q)
    for i,j in q:
        if i in f and j not in g:return False
        for a,b in zip(d[i],e[j]):
            p=(a,b)
            if p not in seen:seen.add(p);q.append(p)
    return True

def phase_dfa(d,f):
    l=[0];li={0:0};r=[];ri={};L=[];R=[]
    def add_r(q):
        if q not in ri:ri[q]=len(r);r.append(q)
        return ri[q]
    for q in l:
        row=[]
        for j in d[q][:2]:
            if j not in li:li[j]=len(l);l.append(j)
            row.append(li[j])
        row.append(add_r(d[q][2]));L.append(row)
    for q in r:R.append([add_r(j) for j in d[q][:2]])
    acc={i for i,q in enumerate(r) if q in f}
    assert acc and all(all(j in acc for j in R[i]) for i in acc),"accepted right language is not a bit sink"
    # All accepting right states have identical bit-only language and
    # may be collapsed to the single absorbing badState.
    rem=[i for i in range(len(r)) if i not in acc]
    mapr={i:0 for i in acc};mapr.update({i:j+1 for j,i in enumerate(rem)})
    return [[[a,b,mapr[c]] for a,b,c in L],[[0,0]]+[[mapr[a],mapr[b]] for a,b in (R[i] for i in rem)]]

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--samples",type=int,default=2000)
    p.add_argument("--order",choices=["bfs","positive","negative","reverse"],default="bfs")
    p.add_argument("--steps",type=int,default=100)
    p.add_argument("--cap",type=int,default=100000)
    p.add_argument("--output",type=pathlib.Path,default=pathlib.Path("."))
    a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
    words=sample_words(a.samples);d,f=bad0();T=transducer();t=time.monotonic()
    for i in range(a.steps):
        ans=step(d,f,T,a.cap)
        if ans is None:print("Preimage cap",i,flush=True);break
        (e,g),raw=ans
        if inclusion(e,g,d,f):
            candidate=phase_dfa(d,f)
            cert=build(candidate)
            (a.output/"candidate.json").write_text(json.dumps(candidate))
            (a.output/"finite-cert.json").write_text(json.dumps(cert))
            print("UNBOUNDED PREIMAGE AND FINITE CONDITIONS PASS",i,len(d),flush=True)
            return
        widened,conflict=quotient(e,g,words,a.order)
        if widened is None:
            print("Sample conflict",i,conflict[0],conflict[1][:500],flush=True)
            break
        d,f=widened
        assert inclusion(e,g,d,f),"not an overapproximation"
        print(i,"exact",len(e),"raw",raw,"quotient",len(d),"sec",round(time.monotonic()-t,2),flush=True)
        (a.output/"last-dfa.json").write_text(json.dumps([d,sorted(f)]))
    print("No inductive certificate found; no machine decision implied",flush=True)
if __name__=="__main__":main()
