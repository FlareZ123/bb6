#!/usr/bin/env python3
"""Untrusted candidate search for the regular scanner invariants.

Usage: python scan_discover.py TABLE [OUTPUT.json]
TABLE is the six-state transition string, e.g. the table of AutoScan608.
The resulting JSON is a discovery descriptor, NOT a Lean certificate.
The kernel-checked examples in this directory give the proof templates.
"""
from collections import defaultdict, deque
from functools import lru_cache
from pathlib import Path
import json
import sys

def parse(t):
    t=t.replace('_','')
    assert len(t)==36
    return [None if x=='---' else (int(x[0]),x[1]=='R',ord(x[2])-65)
            for x in [t[i:i+3] for i in range(0,36,3)]]

def step(p,c):
    q,l,r=c
    m=p[2*q+int(l[0] if l else '0')]
    if m is None:return None
    w,d,q=m;w=str(w)
    return (q,(r[0] if r else '0')+w+l[1:],r[1:]) if d else (q,l[1:],w+r)

def safe_step(p,c):
    q,l,r=c
    if l.startswith('L'):return None,'L'
    m=p[2*q+int(l[0] if l else '0')]
    if m is None:return None,'hole'
    w,d,q=m;w=str(w)
    if d and r.startswith('R'):return None,'R'
    return ((q,(r[0] if r else '0')+w+l[1:],r[1:]) if d else (q,l[1:],w+r)),None

def local_rules(p,q=1,pre='0',maxdepth=13,maxsteps=500):
    @lru_cache(None)
    def unwind(a):
        c=(q,a+'L','R')
        for n in range(1,maxsteps+1):
            c,err=safe_step(p,c)
            if err:return None
            if c[0]==q and c[1]=='L' and c[2].endswith('R'):return c[2][:-1],n
        return None
    def detect(x,tail=True):
        c=(q,pre+'L',x+('R' if tail else ''))
        seen=set()
        for k in range(1,maxsteps+1):
            if c in seen:return None,'cycle'
            seen.add(c);c,err=safe_step(p,c)
            if err:return None,err
            s,l,r=c
            if s!=q:continue
            if tail and not r.endswith('R'):raise ValueError('lost R')
            r=r[:-1] if tail else r
            if l=='L':return ('stop',x,r,k),None
            if not tail:continue
            if l.startswith(pre) and l.endswith('L') and len(l)>len(pre)+1 and len(r)<len(x):
                a=l[len(pre):-1];u=unwind(a)
                if u:return ('rec',x,r,u[0],a,k,u[1]),None
        return None,'long'
    queue=deque(['']);rules={};terminal={};bad=[]
    while queue:
        x=queue.popleft();z,err=detect(x,False)
        if z:terminal[x]=z
        r,err=detect(x)
        if r:rules[x]=r
        elif err=='R' and len(x)<maxdepth:queue.extend([x+'0',x+'1'])
        else:bad.append((x,err))
    return rules,terminal,bad

def scan(r,rules,terminal):
    out='';cost=0
    while True:
        if r in terminal:
            op=terminal[r];return out+op[2],cost+op[3]
        rule=next((v for k,v in rules.items() if r.startswith(k)),None)
        if rule is None:return None
        if rule[0]=='stop':
            _,x,y,k=rule;return out+y+r[len(x):],cost+k
        _,x,z,y,a,k,l=rule
        r=z+r[len(x):];out+=y;cost+=k+l

def getstages(p,N=300000):
    c=(0,'','');g=defaultdict(list)
    for n in range(N):
        q,l,r=c
        if q==1 and l.startswith('0') and len(l)<=35 and len(r)>=3 and len(g[l])<300:
            g[l].append((n,r))
        c=step(p,c)
        if c is None:break
    return sorted([(len(set(w for _,w in xs)),l,xs) for l,xs in g.items() if len(xs)>=10],reverse=True)

def wrap(p,l,prefix,maxsteps=500):
    c=(1,l[1:],prefix+'R')
    for n in range(1,maxsteps+1):
        c,e=safe_step(p,c)
        if e:return None
        if c[0]==1 and c[1]==l and c[2].endswith('R'):return c[2][:-1],n
    return None

def discover(p,stages,maxdepth=13,maxsteps=500,stage_limit=25):
    r,t,b=local_rules(p,maxdepth=maxdepth,maxsteps=maxsteps)
    if not r:return None
    for _,l,xs in stages[:stage_limit]:
        sample=[]
        for (n,w),(m,v) in zip(xs,xs[1:]):
            y=scan(w,r,t)
            if y is None:break
            sample.append((w,v,y[0],m-n,y[1]))
        if len(sample)<min(30,len(xs)-1):continue
        common=sample[0][2]
        for _,_,y,_,_ in sample:
            while not y.startswith(common):common=common[:-1]
        for k in range(min(30,len(common))+1):
            a=common[:k];z=wrap(p,l,a,maxsteps=maxsteps)
            if z is None:continue
            b,cost=z
            if all(b+y[k:]==v and cs+cost==delta for _,v,y,delta,cs in sample):
                return l,xs,a,b,cost,r,t
    return None

class Trans:
    def __init__(self,rules,terms):self.rules=rules;self.terms=terms
    @lru_cache(None)
    def tick(self,state,b):
        buf,skip=state
        if buf=='C':out=b
        else:
            buf+=b;out=''
            while True:
                op=next((v for k,v in self.rules.items() if buf.startswith(k)),None)
                if op is None:
                    if not any(k.startswith(buf) for k in self.rules):return None
                    break
                if op[0]=='stop':
                    _,x,y,k=op;out+=y+buf[len(x):];buf='C';break
                _,x,z,y,a,k,l=op;out+=y;buf=z+buf[len(x):]
        take=min(skip,len(out))
        if out[:take]!='0'*take:return None
        return (buf,skip-take),out[take:]
    @lru_cache(None)
    def finish(self,state):
        buf,skip=state
        if buf=='C':out=''
        elif buf in self.terms:out=self.terms[buf][2]
        else:return None
        if len(out)<skip or out[:skip]!='0'*skip:return None
        return out[skip:]

class DFA:
    def __init__(self,k,words):
        self.k=k;self.edges=set();self.ends=set();self.states=set()
        for w in words:self.add(w)
    def add(self,w):
        s='';self.states.add(s)
        for b in w:
            self.edges.add((s,b));s=(s+b)[-self.k:];self.states.add(s)
        self.ends.add(s)
    def step(self,s,b):return (s+b)[-self.k:] if (s,b) in self.edges else None
    def run(self,s,w):
        for b in w:
            if s is None:return None
            s=self.step(s,b)
        return s

def check(d,T,skip,prefix):
    start=('',('',skip),d.run('',prefix));prev={start:None};queue=deque([start])
    while queue:
        a=queue.popleft();i,t,o=a
        if i in d.ends:
            end=T.finish(t) if t is not None else None
            if end is None or d.run(o,end) not in d.ends:
                w='';z=a
                while prev[z] is not None:z,b=prev[z];w=b+w
                return w,len(prev)
        for b in '01':
            j=d.step(i,b)
            if j is None:continue
            z=T.tick(t,b) if t is not None else None
            if z is None:t2,o2=None,None
            else:t2,v=z;o2=d.run(o,v)
            x=j,t2,o2
            if x not in prev:prev[x]=a,b;queue.append(x)
    return None,len(prev)

def minimize(k,edges,ends):
    ss=sorted(set(s for s,b in edges)|set((s+b)[-k:] for s,b in edges)|set(ends)|{''})
    trans={s:[(s+b)[-k:] if (s,b) in edges else None for b in '01'] for s in ss}
    trans[None]=[None,None];ss=[None]+ss
    cls={s:int(s in ends) for s in ss}
    while True:
        h={};nc={}
        for s in ss:
            a=(s in ends,*[cls[t] for t in trans[s]])
            if a not in h:h[a]=len(h)
            nc[s]=h[a]
        if nc==cls:break
        cls=nc
    n=max(cls.values())+1;out=[None]*n;accept=[False]*n
    for s in ss:
        c=cls[s];out[c]=[cls[t] for t in trans[s]];accept[c]=s in ends
    assert cls[None]==0
    return cls[''],out,accept

def learn(res):
    l,xs,a,b,cost,r,t=res
    if a.strip('0'):return None
    skip=len(a);trans=Trans(r,t)
    for k in range(3,42):
        d=DFA(k,[w for _,w in xs])
        for iteration in range(100):
            w,n=check(d,trans,skip,b)
            if w is None:
                s,dt,da=minimize(k,d.edges,d.ends)
                print('SUCCESS',k,iteration,len(dt),n,file=sys.stderr)
                return [l,xs[0],a,b,cost,r,t,s,dt,da]
            v=scan(w,r,t)
            if v is None or not v[0].startswith(a):break
            d.add(b+v[0][skip:])
    return None

if __name__=='__main__':
    p=parse(sys.argv[1])
    res=discover(p,getstages(p))
    cert=learn(res) if res is not None else None
    if cert is None:raise SystemExit('No inductive scanner candidate found')
    data=json.dumps(cert,separators=(',',':'))
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(data+'\n')
    else:print(data)
