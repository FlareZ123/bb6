"""Exact rational right-scan/left-restore relations for H011 D0Step.

Words are left-stack MSB-first, '#', right-stack LSB-first; outer zeros
are padding.  No marker-five parser assumptions.  Python stdlib only.
"""
from collections import deque, defaultdict
from dataclasses import dataclass
from itertools import product
import argparse, json, random

ALPH = '01#'
I = {c:i for i,c in enumerate(ALPH)}

class Transducer:
    def __init__(self):
        self.edges = []
        self.start = self.node()
        self.end = self.node()
    def node(self):
        self.edges.append([])
        return len(self.edges)-1
    def edge(self, u, v, read='', write=''):
        self.edges[u].append((v,read,write))
    def copy(self, u):
        for b in '01': self.edge(u,u,b,b)
    def reverse(self):
        t=Transducer()
        t.edges=[[] for _ in self.edges]
        t.start,t.end=self.end,self.start
        for u,es in enumerate(self.edges):
            for v,r,w in es: t.edge(v,u,r[::-1],w[::-1])
        return t
    def expanded(self):
        t=Transducer(); t.edges=[[] for _ in self.edges]
        t.start,t.end=self.start,self.end
        for u,es in enumerate(self.edges):
            for v,r,w in es:
                a=u
                for c in r[:-1]:
                    b=t.node(); t.edge(a,b,c,''); a=b
                t.edge(a,v,r[-1:] if r else '',w)
        return t

def consume(virt, pattern):
    """Consume pattern from virtual prefix followed by external input."""
    k=min(len(virt),len(pattern))
    if virt[:k]!=pattern[:k]: return None
    return pattern[k:],virt[k:]

def right_phase(halt=False):
    """Normal endpoint relation, or recognizer of direct right-phase halt.
    In halt mode output is irrelevant; every accepted input halts before
    the first even right-stack boundary.  Raw words may have outer zeros.
    """
    t=Transducer(); t.copy(t.start); t.copy(t.end)
    # After a merge there can be 4 or 1 virtual ones; no larger buffer.
    states={v:t.node() for v in ('','1','1111')}
    t.edge(t.start,states[''],'#','')
    rules=[('111','011',''),('10','11',''),('11000','00111',''),('11001','0','1111')]
    for v,q in states.items():
        for pat,out,add in rules:
            got=consume(v,pat)
            if got is None: continue
            read,rest=got
            assert not (add and rest)
            t.edge(q,states[add+rest],read,out)
        if halt:
            got=consume(v,'1101')
            if got is not None:
                read,rest=got; assert not rest
                t.edge(q,t.end,read,'')
        elif v=='':
            t.edge(q,t.end,'0','#0')
    return t

def left_phase():
    """Complete even-to-odd restoration, constructed in reverse orientation.
    The output holds back the last zero of each even right stack, which
    the next restore macro will consume. The left virtual prefix is 11/111.
    """
    t=Transducer(); t.copy(t.start);t.copy(t.end)
    states={v:t.node() for v in ('','11','111')}
    t.edge(t.start,states[''],'0#','')
    for virt,q in states.items():
        for n,v2 in ((3,'11'),(4,'111')):
            got=consume(virt,'1'*n)
            if got is None:continue
            read,rest=got; assert not rest
            a=t.node()
            t.edge(q,a,read,'11')
            t.edge(a,a,'11','00')
            t.edge(a,states[v2],'0','')
        got=consume(virt,'110')
        if got is not None:
            read,rest=got;assert not rest
            a=t.node()
            t.edge(q,a,read,'11111')
            t.edge(a,a,'1','1')
            t.edge(a,t.end,'0','#')
    return t.reverse()

@dataclass
class DFA:
    delta:list
    accept:list
    start:int=0
    def run(self,w,q=None):
        q=self.start if q is None else q
        for c in w:q=self.delta[q][I[c]]
        return q
    def has(self,w):return self.accept[self.run(w)]
    def live(self):
        rev=[[] for _ in self.delta];ok=self.accept[:];todo=deque(i for i,b in enumerate(ok) if b)
        for q,row in enumerate(self.delta):
            for v in row:rev[v].append(q)
        while todo:
            for u in rev[todo.popleft()]:
                if not ok[u]:ok[u]=True;todo.append(u)
        return ok
    def minimize(self):
        cls=list(map(int,self.accept));old=-1
        while True:
            keys={};new=[]
            for q,row in enumerate(self.delta):
                key=(cls[q],*(cls[v] for v in row))
                new.append(keys.setdefault(key,len(keys)))
            cls=new
            if len(keys)==old:break
            old=len(keys)
        reps=[0]*len(keys)
        for q,c in enumerate(cls):reps[c]=q
        return DFA([[cls[v] for v in self.delta[q]] for q in reps],[self.accept[q] for q in reps],cls[self.start])

class NFA:
    def __init__(self):self.edges=[];self.accept=[]
    def node(self,accept=False):
        self.edges.append([set() for _ in range(4)]);self.accept.append(accept);return len(self.edges)-1
    def edge(self,u,v,c=''):self.edges[u][0 if c=='' else I[c]+1].add(v)
    def determinize(self,starts,limit=200000):
        rev=[[] for _ in self.edges];live=self.accept[:];todo=deque(i for i,b in enumerate(live) if b)
        for q,row in enumerate(self.edges):
            for es in row:
                for v in es:rev[v].append(q)
        while todo:
            for u in rev[todo.popleft()]:
                if not live[u]:live[u]=True;todo.append(u)
        def closure(xs):
            s={x for x in xs if live[x]};q=list(s)
            for v in q:
                for u in self.edges[v][0]:
                    if live[u] and u not in s:s.add(u);q.append(u)
            return frozenset(s)
        ss=[];ids={};delta=[];accept=[]
        def add(xs):
            x=closure(xs)
            if x not in ids:
                if len(ss)>=limit:raise RuntimeError(f'determinization limit {limit}')
                ids[x]=len(ss);ss.append(x)
            return ids[x]
        add(starts)
        for s in ss:
            accept.append(any(self.accept[q] for q in s))
            delta.append([add(v for q in s for v in self.edges[q][c+1]) for c in range(3)])
        return DFA(delta,accept).minimize()

def saturate(d,limit=200000):
    """Closure under insertion/removal of outer zero padding."""
    n=NFA()
    # right quotient by 0*: mark states whose zero orbit meets acceptance.
    rev=[[] for _ in d.delta];ok=d.accept[:];todo=deque(i for i,b in enumerate(ok) if b)
    for q,row in enumerate(d.delta):rev[row[0]].append(q)
    while todo:
        for u in rev[todo.popleft()]:
            if not ok[u]:ok[u]=True;todo.append(u)
    for b in ok:n.node(b)
    for q,row in enumerate(d.delta):
        for c,v in zip(ALPH,row):n.edge(q,v,c)
    start=n.node();tail=n.node(True);n.edge(start,start,'0');n.edge(tail,tail,'0')
    for q,b in enumerate(ok):
        if b:n.edge(q,tail)
    q=d.start;seen=set()
    while q not in seen:
        seen.add(q);n.edge(start,q);q=d.delta[q][0]
    return n.determinize([start],limit)

def preimage(t,d,limit=200000):
    """Exact raw relation preimage followed by numeric padding saturation."""
    t=t.expanded();n=NFA();ids={};todo=[];live=d.live()
    def node(q,r):
        x=(q,r)
        if x not in ids:
            ids[x]=n.node(q==t.end and d.accept[r]);todo.append(x)
        return ids[x]
    start=node(t.start,d.start)
    for q,r in todo:
        a=node(q,r)
        for v,c,w in t.edges[q]:
            z=d.run(w,r)
            if live[z]:n.edge(a,node(v,z),c)
    return saturate(n.determinize([start],limit),limit)

def union(a,b,limit=200000):
    ss=[];ids={};delta=[];accept=[]
    def add(x):
        if x not in ids:
            if len(ss)>=limit:raise RuntimeError('union limit')
            ids[x]=len(ss);ss.append(x)
        return ids[x]
    add((a.start,b.start))
    for u,v in ss:
        accept.append(a.accept[u] or b.accept[v]);delta.append([add(x) for x in zip(a.delta[u],b.delta[v])])
    return DFA(delta,accept).minimize()

def hazard_language():
    return preimage(right_phase(True),DFA([[0,0,0]],[True]))

def encode(l,r):return (bin(l)[2:] if l else '')+'#'+(bin(r)[2:][::-1] if r else '')
def decode(w):
    l,r=w.split('#');return int(l or '0',2),int(r[::-1] or '0',2)
def normal(w):return w.lstrip('0').rstrip('0')

def outputs(t,w):
    """Enumerate all raw outputs on a fixed padded input; finite here."""
    todo=[(t.start,0,'')];seen=set(todo);out=set()
    for q,i,s in todo:
        if q==t.end and i==len(w):out.add(normal(s))
        for v,r,z in t.edges[q]:
            if w.startswith(r,i):
                x=(v,i+len(r),s+z)
                if x not in seen:seen.add(x);todo.append(x)
    return out

def pre(n,a):return ((a+1)<<n)-1

def direct(l,r):
    """Independent transcription of D0Step, returns (l,r,cost) or None."""
    if r&1:
        if r%8==7:return 8*l+3,r//8,7
        if r%4==1:return 4*l+3,r//4,8
        if r%16==11:return None
        if r%32==3:return 32*l+7,r//32,5
        return 2*l,16*(r//32)+15,9
    if l%4!=3:raise ValueError('invalid')
    k=((l+1)&-(l+1)).bit_length()-1
    a=l>>(k+1);b=r//2
    if k==2:
        h=((a+1)&-(a+1)).bit_length()-1
        return a>>(h+1),pre(5+h,b),12+h
    if k%2:
        m=(k-3)//2;return 4*a+3,2*(4**m*(4*b+3)),2*m+8
    m=(k-4)//2;return 8*a+7,2*(4**m*(4*b+3)),2*m+10

def phase(l,r,right):
    n=0
    while bool(r&1)==right:
        x=direct(l,r)
        if x is None:return None,n+5
        l,r,c=x;n+=c
    return (l,r),n

TABLE='1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB'.replace('_','')
def primitive(l,r,n):
    q=3;r*=2
    for i in range(n):
        s=TABLE[6*q+3*(r&1):6*q+3*(r&1)+3]
        if s=='---':return None,i+1
        b=int(s[0]);q=ord(s[2])-65
        if s[1]=='R':l,r=2*l+b,r//2
        else:l,r=l//2,l%2+2*b+4*(r//2)
    assert q==3 and r%2==0
    return (l,r//2),n

def check(seed=12345,samples=5000):
    rng=random.Random(seed);R=right_phase();L=left_phase();H=hazard_language();count=[0,0,0]
    cases=[(l,r) for l in range(16) for r in range(32) if r&1 or l%4==3]
    for _ in range(samples):
        l=rng.getrandbits(rng.randrange(1,100));r=rng.getrandbits(rng.randrange(1,100));
        if r%2==0:l|=3
        cases.append((l,r))
    for l,r in cases:
        right=bool(r&1);x,n=phase(l,r,right)
        assert primitive(l,r,n)==(x,n),(l,r,x,n)
        w='0000'+encode(l,r)+'0000';out=outputs(R if right else L,w)
        assert out==({encode(*x)} if x is not None else set()),(l,r,x,out)
        if right:
            assert H.has(encode(l,r))==(x is None),(l,r,x)
            count[0 if x is not None else 1]+=1
        else:count[2]+=1
    return {'seed':seed,'cases':len(cases),'normal_right':count[0],'halt_right':count[1],'left':count[2], 'right_states':len(R.edges),'left_states':len(L.edges),'hazard_states':len(H.delta)}

def backwards(depth,limit=200000):
    R,L=right_phase(),left_phase();H=hazard_language();U=H
    start=encode(0,127);rows=[]
    for i in range(depth+1):
        row={'rounds':i,'states':len(U.delta),'empty_left_127_unsafe':U.has(start)}
        rows.append(row);print(json.dumps(row),flush=True)
        if i==depth or row['empty_left_127_unsafe']:break
        V=preimage(L,U,limit);W=preimage(R,V,limit);U2=union(H,W,limit)
        # Monotone sequence by induction; equivalent minimized DFAs can
        # be tested by product search (not merely state counts).
        if equivalent(U,U2):
            print('FIXED POINT',flush=True);break
        U=U2
    return rows,U

def equivalent(a,b):
    todo=[(a.start,b.start)];seen=set(todo)
    for u,v in todo:
        if a.accept[u]!=b.accept[v]:return False
        for z in zip(a.delta[u],b.delta[v]):
            if z not in seen:seen.add(z);todo.append(z)
    return True

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=0);p.add_argument('--limit',type=int,default=200000);p.add_argument('--samples',type=int,default=5000);a=p.parse_args()
    print(json.dumps(check(samples=a.samples)),flush=True)
    if a.depth:backwards(a.depth,a.limit)
