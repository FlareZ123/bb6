#!/usr/bin/env python3
"""Exact bounded-run reverse DFA certificate and counterexample refinement.

T[q][a] reads run a right-to-left, with empty suffix state 0.
The relation closure is the finite proof search in F224RunCertificate.lean.
An accepted witness still needs kernel elaboration of Valid.
"""
import argparse
import json
from collections import defaultdict
from functools import lru_cache


def emit_runs(a, g, p=0):
    out = []
    for i in range(a):
        if g ^ ((a-1-i)&1):
            p += 1
        else:
            out.append(p)
            p = 0
    return tuple(out), p


def fstep(s):
    k = 0
    while k+1 < len(s) and s[k+1] == 1:
        k += 2
    a,b,c,d = (s[k:]+(0,0,0,0))[:4]
    def alt(a,g):
        return ''.join(str(g^((a-1-i)%2)) for i in range(a))
    pre = ''.join(alt(s[i],0)+'111' for i in range(0,k,2))
    if b >= 2:
        out = pre+alt(a,0)+'1110'+'1'*(b-2)+'0'
        tail = s[k+2:]
    elif c >= 1:
        out = pre+alt(a,1)+'010'+'1'*c+'0'
        tail = s[k+3:]
    elif d >= 1:
        return None
    else:
        out = pre+alt(a,1)+'01110'
        tail = s[k+4:]
    return tuple(map(len,out.split('0')[:-1]))+tail


def qword(T,w,q=0):
    for x in reversed(w):
        q = T[q][x]
    return q


def run_relation(T,M=7):
    assert M >= 3 and T and all(len(row)==M+1 for row in T)
    assert all(0<=q<len(T) for row in T for q in row)
    reach={0:()}; Q=[0]
    for q in Q:
        for x in range(M+1):
            t=T[q][x]
            if t not in reach:
                reach[t]=(x,)+reach[q]; Q.append(t)
    R={}; B={}; queue=[]
    def offer(q,f,tail,w):
        k=(q,f,tail)
        if k not in R:
            R[k]=w; queue.append(k)
    def bad(q,w):
        if q not in B: B[q]=w
    def base(u,v,q,w):
        qi=qword(T,u,q)
        if v is None or any(x>M for x in v):
            bad(qi,u+w); return
        assert v
        offer(qi,v[0],qword(T,v[1:],q),u+w)
    for u in [()]+[(a,)+(0,)*j for a in range(M+1) for j in range(3)]:
        base(u,fstep(u),0,())
    for q,w in reach.items():
        for a in range(M+1):
            for b in range(2,M+1):
                u=(a,b); base(u,fstep(u),q,w)
            for c in range(1,M+1):
                u=(a,0,c); base(u,fstep(u),q,w)
            u=(a,0,0,0); base(u,fstep(u),q,w)
            for d in range(1,M+1):
                base((a,0,0,d),None,q,w)
    scans=[emit_runs(a,0)[0] for a in range(M+1)]
    for q,f,t in queue:
        w=R[q,f,t]
        for a in range(M+1):
            qi=qword(T,(a,1),q); u=(a,1)+w
            if f+3>M:
                bad(qi,u); continue
            v=scans[a]
            if v:
                offer(qi,v[0],qword(T,v[1:]+(f+3,),t),u)
            else:
                offer(qi,f+3,t,u)
    Bqueue=list(B)
    for q in Bqueue:
        for a in range(M+1):
            qi=qword(T,(a,1),q)
            if qi not in B:
                B[qi]=(a,1)+B[q]; Bqueue.append(qi)
    edges={}
    for (q,f,t),w in R.items():
        edges.setdefault((q,T[t][f]),w)
    seed=qword(T,(3,)); A={seed:None}; Q=[seed]
    adj=defaultdict(set)
    for q,r in edges: adj[q].add(r)
    for q in Q:
        for r in adj[q]:
            if r not in A:
                A[r]=q; Q.append(r)
    return edges,B,A,reach,R


def minimize_dfa(T,labels):
    def ids(xs):
        m={}; return [m.setdefault(x,len(m)) for x in xs]
    cls=ids(labels)
    while True:
        new=ids([(cls[i],)+tuple(cls[x] for x in row) for i,row in enumerate(T)])
        if new==cls: break
        cls=new
    reps={}
    for i,c in enumerate(cls): reps.setdefault(c,i)
    remap={cls[0]:0}; Q=[cls[0]]; U=[]; L=[]
    for c in Q:
        i=reps[c]; row=[]
        for t in T[i]:
            d=cls[t]
            if d not in remap: remap[d]=len(Q); Q.append(d)
            row.append(remap[d])
        U.append(row); L.append(labels[i])
    return U,L


def preimage(T,M=7,target=None,limit=500000):
    scanP=[emit_runs(a,0)[0] for a in range(M+1)]
    blank=[fstep((a,)) for a in range(M+1)]
    t1={(a,b):fstep((a,b)) for a in range(M+1) for b in range(2,M+1)}
    t2={(a,c):fstep((a,0,c)) for a in range(M+1) for c in range(1,M+1)}
    def sm(pref,q):
        if any(x>M for x in pref): return (-1,-1)
        return pref[0],qword(T,pref[1:],q)
    @lru_cache(None)
    def step(st,x):
        p,*a=st; out=[]
        if p=='c':
            q,=a
            out.append(('c',T[q][x]))
            if x>=2: out.append(('t1',q,x))
            if x>=1: out.extend([('t2',q,x,0),('bad',0)])
            else: out.append(('t3',q,1))
        elif p=='t1':
            q,b=a; out.append(('s',*sm(t1[x,b],q)))
        elif p=='t2':
            q,b,n=a
            if n==0:
                if x==0: out.append(('t2',q,b,1))
            else: out.append(('s',*sm(t2[x,b],q)))
        elif p=='t3':
            q,n=a
            if n==3: out.append(('s',*sm(blank[x],q)))
            elif x==0: out.append(('t3',q,n+1))
        elif p=='bad':
            n,=a
            if n==2: out.append(('s',-1,-1))
            elif x==0: out.append(('bad',n+1))
        elif p=='short':
            n,=a; out.append(('s',*sm(blank[x],0)))
            if x==0 and n<2: out.append(('short',n+1))
        elif p=='s':
            if x==1: out.append(('a',*a))
        elif p=='a':
            f,t=a
            if f<0: out.append(('s',-1,-1))
            else: out.append(('s',*sm(scanP[x]+(f+3,),t)))
        else: raise ValueError(st)
        return tuple(out)
    start=frozenset([('c',0),('s',*sm((0,3),0)),('short',0)])
    Q=[start]; ix={start:0}; U=[]; L=[]
    for S in Q:
        ss={(-1 if f<0 else T[t][f]) for p,f,t in (s for s in S if s[0]=='s')}
        assert len(ss)==1,(S,ss)
        label=next(iter(ss)); L.append(label if target is None else label in target)
        row=[]
        for x in range(M+1):
            t=frozenset(y for st in S for y in step(st,x))
            if t not in ix: ix[t]=len(Q); Q.append(t)
            row.append(ix[t])
        U.append(row)
        if len(Q)>limit: return None,len(Q)
    return minimize_dfa(U,L),len(Q)


def refine_batch(T,L,M=7,limit=250000):
    E,B,A,Q,R=run_relation(T,M)
    if not set(B)&set(A):
        return {'cert':T,'acc':sorted(A)}
    adj=defaultdict(set); rev=defaultdict(set)
    for q,r in E: adj[q].add(r); rev[r].add(q)
    certain=set(B)-{q for q in B if adj[q]}
    # A bad class need not be universally bad. Use only a conservative
    # refinement predicate here; exact closure, not this heuristic, accepts.
    front=list(certain)
    for r in front:
        for q in rev[r]:
            if q not in certain and q not in B and adj[q] and adj[q]<=certain:
                certain.add(q); front.append(q)
    boundary={q for q in A if adj[q]&certain}
    if not boundary:
        certain=set(B); boundary={q for q in A if adj[q]&certain}
    if not boundary:
        # Split by exact one-step bad/overflow language.
        target={-1}; boundary=set(A)
    else:
        target=certain|{-1}
    U,n=preimage(T,M,target=target,limit=limit)
    if U is None: return {'limit':n,'k':len(T)}
    V,W=U
    P=[(0,0)]; idx={(0,0):0}; TR=[]; LL=[]
    for a,b in P:
        LL.append((L[a],bool(W[b]) if a in boundary else False))
        row=[]
        for x in range(M+1):
            p=(T[a][x],V[b][x])
            if p not in idx: idx[p]=len(P); P.append(p)
            row.append(idx[p])
        TR.append(row)
        if len(P)>limit: return {'product_limit':len(P),'k':len(T)}
    T2,L2=minimize_dfa(TR,LL)
    return {'next':(T2,L2),'k':len(T),'boundary':len(boundary),'reach':len(A),
            'preimage':(n,len(V)),'prod':len(P)}


def export(T,M,path):
    T,_=minimize_dfa(T,list(range(len(T))))
    E,B,A,Q,R=run_relation(T,M)
    print(json.dumps(dict(states=len(T),relation=len(R),bad=len(B),accepted=len(A),
                          conflicts=sorted(set(B)&set(A)))))
    if set(B)&set(A): return False
    with open(path,'w') as f:
        json.dump(dict(M=M,T=T,acc=sorted(A),bad=sorted(B),rel=sorted(R)),f)
    return True


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--M',type=int,default=7)
    p.add_argument('--rounds',type=int,default=5)
    p.add_argument('--limit',type=int,default=250000)
    p.add_argument('--check',help='JSON file with T matrix')
    p.add_argument('--out',default='certificate.json')
    a=p.parse_args()
    M=a.M
    if a.check:
        with open(a.check) as f: data=json.load(f)
        return 0 if export(data['T'] if isinstance(data,dict) else data,M,a.out) else 1
    # The exact one-step safety language starts the search.
    (T,L),_=preimage([[0]*(M+1)],M,target={-1},limit=a.limit)
    for i in range(a.rounds):
        v=refine_batch(T,L,M,a.limit)
        print(i,{k:x for k,x in v.items() if k not in ('next','cert')},flush=True)
        if 'cert' in v: return 0 if export(T,M,a.out) else 1
        if 'next' not in v: return 2
        T2,L2=v['next']
        if T2==T: return 2
        T,L=T2,L2
    return 2


if __name__=='__main__':
    raise SystemExit(main())
