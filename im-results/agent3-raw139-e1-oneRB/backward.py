#!/usr/bin/env python3
"""Exact finite backward regular reachability at E boundaries.
The alphabet is 0,1,E; right tails are arbitrary. No widening.
"""
from collections import deque
import sys,time,json
A='01E'; IDX={c:i for i,c in enumerate(A)}
def minimize(d,final):
    n=len(d); c=[int(i in final) for i in range(n)]
    while True:
        mp={}; c2=[]
        for i,row in enumerate(d):
            sig=(c[i],*(c[x] for x in row)); c2.append(mp.setdefault(sig,len(mp)))
        if len(mp)==len(set(c)):break
        c=c2
    c=c2
    reps=[None]*len(mp)
    for i,x in enumerate(c):reps[x]=i
    q=[c[0]]; ids={c[0]:0}; D=[];F=set()
    for x in q:
        if reps[x] in final:F.add(len(D))
        row=[]
        for y in d[reps[x]]:
            z=c[y]
            if z not in ids:ids[z]=len(q);q.append(z)
            row.append(ids[z])
        D.append(tuple(row))
    return D,F
class Transducer:
    def __init__(self):self.edges=[];self.finals=set();self.start=self.new()
    def new(self):self.edges.append([]);return len(self.edges)-1
    def edge(self,a,b,i,o):self.edges[a].append((i,o,b))
    def chunk(self,a,b,inp,out):
        if not inp:self.edge(a,b,None,out);return
        for j,c in enumerate(inp):
            dest=b if j==len(inp)-1 else self.new()
            self.edge(a,dest,IDX[c],out if j==0 else '')
            a=dest
    def rule(self,src,dst,before,after,loop=None):
        a=self.new();self.edge(src,a,None,'')
        if loop:
            b=self.new();self.chunk(a,b,*before)
            self.chunk(b,b,*loop)
            self.chunk(b,dst,*after)
        else:self.chunk(a,dst,*before)
def transducer():
    T=Transducer(); pre=T.new(); suf=T.new()
    T.edge(T.start,pre,None,'')
    for c in '01':T.edge(pre,pre,IDX[c],c);T.edge(suf,suf,IDX[c],c)
    T.finals.add(suf)
    T.rule(pre,suf,('E','E'),None)
    for x,y in [('E01','10E'),('E0000','1E101'),('E0010','11E01'),('E0011','E1010'),('E100','E101'),('E110','1E01')]:T.rule(pre,suf,(x,y),None)
    for b in '01':T.rule(pre,suf,(b+'E111','E'+b+'010'),None)
    T.rule(T.start,suf,('E111','E0010'),None)
    T.rule(pre,suf,('10','E11'),('E101','101'),('11','10'))
    T.rule(T.start,suf,('','E01'),('E101','101'),('11','10'))
    for b in '01':T.rule(pre,suf,(b+'101','E'+b+'010'),('E101','101'),('11','10'))
    T.rule(T.start,suf,('101','E0010'),('E101','101'),('11','10'))
    for b in '01':T.rule(pre,suf,(b+'10','E'+b+'01'),('E0001','0101'),('11','01'))
    T.rule(T.start,suf,('10','E001'),('E0001','0101'),('11','01'))
    T.rule(pre,suf,('101','E111'),('E0001','0101'),('11','01'))
    T.rule(T.start,suf,('1','E011'),('E0001','0101'),('11','01'))
    return T
VALID=[(4,1,3),(2,1,3),(4,1,3),(3,3,4),(4,4,4)]
def bad0():
    states=[('l',0),('l',1),('dead',),('ok',),('r','0001'),('r','101')]
    ids={x:i for i,x in enumerate(states)};d=[];f=set()
    for s in states:
        if s==('dead',):r=[s]*3
        elif s==('ok',):r=[s,s,('dead',)];f.add(len(d))
        elif s[0]=='l':r=[('dead',),('l',1-s[1]),('r','101' if s[1] else '0001')]
        elif s[0]=='r':
            x=s[1];r=[('r',x[1:]) if len(x)>1 else ('ok',) if x[0]==c else ('dead',) for c in '01']+ [('dead',)]
            for i,c in enumerate('01'):
                if x[0]!=c:r[i]=('dead',)
        row=[]
        for x in r:
            if x not in ids:ids[x]=len(states);states.append(x)
            row.append(ids[x])
        d.append(tuple(row))
    return minimize(d,f)
def step(d,final,T,cap=200000):
    n=len(d)
    outs={o for es in T.edges for _,o,_ in es}
    jump={o:[i for i in range(n)] for o in outs}
    for o in outs:
        for i in range(n):
            j=i
            for c in o:j=d[j][IDX[c]]
            jump[o][i]=j
    ecl={}
    def cl(p):
        if p in ecl:return ecl[p]
        ts,ds=divmod(p,n);r={p}
        for i,o,k in T.edges[ts]:
            if i is None:r.update(cl(k*n+jump[o][ds]))
        r=frozenset(r);ecl[p]=r;return r
    ecache={}
    def move(p,a):
        k=(p,a)
        if k in ecache:return ecache[k]
        ts,ds=divmod(p,n);s=set()
        for i,o,j in T.edges[ts]:
            if i==a:s.update(cl(j*n+jump[o][ds]))
        ecache[k]=frozenset(s);return ecache[k]
    start=(0,cl(T.start*n));states=[start];ids={start:0};D=[];F=set()
    for v,s in states:
        if len(states)>cap:return None
        if v==3 and any(p//n in T.finals and p%n in final for p in s):F.add(len(D))
        row=[]
        for a in range(3):
            v2=VALID[v][a]
            if v2==4:dest=(4,frozenset())
            else:
                ss=set()
                for p in s:ss.update(move(p,a))
                dest=(v2,frozenset(ss))
            if dest not in ids:ids[dest]=len(states);states.append(dest)
            row.append(ids[dest])
        D.append(tuple(row))
    return minimize(D,F),len(states)
def accepted(d,f,w):
    q=0
    for c in w:q=d[q][IDX[c]]
    return q in f
def infinite_zero_accept(d,f,w):
    q=0
    for c in w:q=d[q][IDX[c]]
    seen=set()
    while q not in seen:
        if q in f:return True
        seen.add(q);q=d[q][0]
    return False
if __name__=='__main__':
    T=transducer();d,f=bad0();print('initial',len(d),flush=True)
    for k in range(1,int(sys.argv[1])+1):
        a=time.time();r=step(d,f,T,int(sys.argv[2]) if len(sys.argv)>2 else 200000)
        if r is None:print('cap hit',k);break
        (d2,f2),raw=r
        print(k,'min',len(d2),'raw',raw,'final',len(f2),'root',infinite_zero_accept(d2,f2,'E101'),'secs',round(time.time()-a,3),flush=True)
        if d2==d and f2==f:print('FIXPOINT');break
        if infinite_zero_accept(d2,f2,'E101'):print('root in bad language');break
        d,f=d2,f2
        if k in [1,2,4,8,16,32,64,128]:json.dump([d,sorted(f)],open('bad'+str(k)+'.json','w'))
