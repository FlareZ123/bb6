"""Length-preserving synchronous full-round relation for H011.
Standard library. Exact finite construction from phase_transducer.py.
"""
from phase_transducer import *
import time

PAIRS=[(a,b) for a in ALPH for b in ALPH];PI={x:i for i,x in enumerate(PAIRS)}

class PairNFA:
    def __init__(self):self.edges=[];self.accept=[]
    def node(self,accept=False):self.edges.append([set() for _ in range(10)]);self.accept.append(accept);return len(self.edges)-1
    def edge(self,u,v,pair=None):self.edges[u][0 if pair is None else PI[pair]+1].add(v)
    def live(self):
        rev=[[] for _ in self.edges];ok=self.accept[:];todo=deque(i for i,b in enumerate(ok) if b)
        for u,row in enumerate(self.edges):
            for es in row:
                for v in es:rev[v].append(u)
        while todo:
            for u in rev[todo.popleft()]:
                if not ok[u]:ok[u]=True;todo.append(u)
        return ok
    def determinize(self,starts,limit=100000):
        live=self.live()
        def closure(xs):
            s={x for x in xs if live[x]};todo=list(s)
            for u in todo:
                for v in self.edges[u][0]:
                    if live[v] and v not in s:s.add(v);todo.append(v)
            return frozenset(s)
        ss=[];ids={};delta=[];acc=[]
        def add(xs):
            x=closure(xs)
            if x not in ids:
                if len(ss)>=limit:raise RuntimeError('pair DFA limit')
                ids[x]=len(ss);ss.append(x)
            return ids[x]
        add(starts)
        for s in ss:
            acc.append(any(self.accept[u] for u in s));delta.append([add(v for u in s for v in self.edges[u][i+1]) for i in range(9)])
        return DFA(delta,acc).minimize()

def potential(t):
    """Check that lag is a state potential, hence all cycles balance."""
    p={t.start:0};todo=[t.start]
    for u in todo:
        for v,r,w in t.edges[u]:
            d=p[u]+len(r)-len(w)
            if v in p:assert p[v]==d,(u,v,d,p[v])
            else:p[v]=d;todo.append(v)
    assert p[t.end]==0
    return p

def synchronize(t):
    """Buffer at most 5 unmatched symbols; pair matching is exact."""
    lag=potential(t);n=PairNFA();ids={};todo=[]
    def add(x):
        if x not in ids:
            u,a,b=x;assert not a or not b;assert len(a)-len(b)==lag[u]
            ids[x]=n.node(u==t.end and not a and not b);todo.append(x)
        return ids[x]
    start=add((t.start,'',''))
    for u,a,b in todo:
        q=ids[u,a,b]
        for v,r,w in t.edges[u]:
            x,y=a+r,b+w;k=min(len(x),len(y));z=add((v,x[k:],y[k:]))
            if not k:n.edge(q,z)
            else:
                for i in range(k):
                    v2=z if i==k-1 else n.node();n.edge(q,v2,(x[i],y[i]));q=v2
                q=ids[u,a,b]
    return n,[start]

def compose(a,b):
    """Synchronous composition; existentially match intermediate symbol."""
    n=PairNFA();ids={};todo=[];al=a.live();bl=b.live()
    def add(x):
        if x not in ids:
            u,v=x;ids[x]=n.node(a.accept[u] and b.accept[v]);todo.append(x)
        return ids[x]
    start=add((a.start,b.start))
    for u,v in todo:
        q=ids[u,v]
        for x,y,z in product(ALPH,repeat=3):
            r=a.delta[u][PI[x,y]];s=b.delta[v][PI[y,z]]
            if al[r] and bl[s]:n.edge(q,add((r,s)),(x,z))
    return n,[start]

def build_round():
    rn,rs=synchronize(right_phase());ln,ls=synchronize(left_phase());r=rn.determinize(rs);l=ln.determinize(ls)
    cn,cs=compose(r,l);c=cn.determinize(cs)
    return r,l,c

def accepts_pair(d,a,b):
    if len(a)!=len(b):return False
    q=d.start
    for x,y in zip(a,b):q=d.delta[q][PI[x,y]]
    return d.accept[q]

def check_closure(d,c,limit=5000000):
    """BFS of synchronous relation × input DFA × complement output DFA.
    Returns witness pair or None. Input language must be padding saturated.
    """
    dl=d.live();cl=c.live();neg=DFA(d.delta,[not b for b in d.accept],d.start);nl=neg.live()
    root=(c.start,d.start,d.start);todo=[root];prev={root:(None,None)}
    for q,u,v in todo:
        if c.accept[q] and d.accept[u] and not d.accept[v]:
            a=[];b=[];x=(q,u,v)
            while x!=root:
                x,(i,j)=prev[x];a.append(i);b.append(j)
            return normal(''.join(reversed(a))),normal(''.join(reversed(b))),len(todo)
        for k,(i,j) in enumerate(PAIRS):
            q2=c.delta[q][k];u2=d.delta[u][I[i]];v2=d.delta[v][I[j]]
            if not cl[q2] or not dl[u2] or not nl[v2]:continue
            z=(q2,u2,v2)
            if z not in prev:
                if len(todo)>=limit:raise RuntimeError('synchronous product limit')
                prev[z]=((q,u,v),(i,j));todo.append(z)
    return None,None,len(todo)

def check_round(samples=5000,seed=20261130):
    R,L,C=build_round();rng=random.Random(seed);good=0;bad=0
    for i in range(samples):
        l=rng.getrandbits(rng.randrange(1,80));r=rng.getrandbits(rng.randrange(1,80))|1
        a='0000'+encode(l,r)+'0000';x,c=phase(l,r,True)
        if x is None:bad+=1;continue
        y,c=phase(*x,False)
        b=encode(*y);assert len(b)<=len(a)
        # There can be several padding placements; exactly one should align.
        hits=[k for k in range(len(a)-len(b)+1) if accepts_pair(C,a,'0'*k+b+'0'*(len(a)-len(b)-k))]
        assert len(hits)==1,(a,b,hits);good+=1
    return {'R':len(R.delta),'L':len(L.delta),'round':len(C.delta),'samples':samples,'normal':good,'halting':bad}

if __name__=='__main__':
    print(json.dumps(check_round()),flush=True)
