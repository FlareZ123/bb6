#!/usr/bin/env python3
"""Exploratory finite-algebra synthesis for RA/LB/RD paired gaps.

Right-to-left DFA; saturate the exact recursive exit and scan rules.
Every output includes a derivation used for concrete counterexample
refinement. A search success is not a proof until checked by
PairedGapFinite.lean. Run: python3 exit_cegar.py --variant RD --seed 1
--rounds 2000 --wall 900 --method monotone.
"""
import argparse, functools, json, random, time
from collections import deque

def exact_engine(v):
    @functools.lru_cache(maxsize=5000)
    def be(w):
        w=w.rstrip('0')
        a=0
        while w.startswith('01',a): a+=2
        if a:
            p,u,n=be(w[a:])
            for k in range(a//2):
                p,u,m=ms(p,u,'01');n+=m+2
            return p,u,n
        if not w:return 2,'01',3
        if w.startswith('0'):return 2,'01'+w[2:],3
        if w.startswith('11'):return 1,'10'+w[2:],3
        if w.startswith('1011'):raise ValueError(('halt',w))
        if w.startswith('10101'):
            p,u,n=be(w[5:])
            p,u,m=ms(p,u,'00110')
            return p,u,n+m+5
        if w.startswith('101'):return 2,'01011'+w[5:],19
        if v==0:return 0,'101'+w[3:],5
        if v==2:return 1,'101'+w[3:],5
        p,u,n=be(w[3:])
        p,u,m=ms(p,u,'110')
        return p,u,n+m+3
    def ms(p,u,P):
        n=0
        for b in P:
            if p==0:u=('1' if b=='0' else '0')+u;p=1 if b=='0' else 2;n+=1
            elif p==2 and b=='0':u='1'+u;p=0;n+=1
            elif p==2:p,u,m=be(u);p,u,k=ms(p,u,'0');n+=1+m+k
            else:p,u,m=be(b+u);n+=m
        return p,u,n
    return be,ms

class DFA:
    def __init__(self,pre0,pre1,empty=0):
        self.pre0=list(pre0);self.pre1=list(pre1);self.empty=empty
        n=len(pre0)
        self.states=list(range(n))
        self.rep=[None]*n;self.rep[empty]=''
        todo=deque([empty])
        while todo:
            i=todo.popleft()
            for b,dst in [('0',self.pre0),('1',self.pre1)]:
                j=dst[i]
                if self.rep[j] is None:
                    self.rep[j]=(b+self.rep[i]).rstrip('0');todo.append(j)
        assert all(w is not None for w in self.rep)
        assert self.pre0[empty]==empty
        self.invs={p:[[] for i in range(n)] for p in ['00','11','1011','10100','100','01','10101']}
        for p,inv in self.invs.items():
            for a in range(n):inv[self.word(p,a)].append(a)
    def word(self,w,a=None):
        if a is None:a=self.empty
        for b in reversed(w):a=(self.pre1 if b=='1' else self.pre0)[a]
        return a

def structured(cap=3,flagged=True):
    # Greedy X-runs, marker signs and capped counts, trailing X count;
    # store pre-leading-one summary to make prepend zero deterministic.
    empty=((0,0,0,0,0),None)
    def addx(s):
        l,p,t,n,f=s
        return (min(l+1,cap),p,min(t+1,cap) if not p else t,n,f)
    def mark(s,p):
        l,q,t,n,f=s
        flag=(1<<min(l,2)) if flagged and p==q==1 and l<=2 else 0
        return (0,p,t,min(n+1,2),f|flag)
    def prepend(a,b):
        s,t=a
        if b:return (mark(s,1),s)
        if a==empty:return a
        if t is not None:return (addx(t),None)
        return (mark(s,2),None)
    states=[empty];ids={empty:0};pre=[[],[]]
    for a in states:
        for b in (0,1):
            t=prepend(a,b)
            if t not in ids:ids[t]=len(states);states.append(t)
            pre[b].append(ids[t])
    return DFA(*pre)

class TraceSolver:
    def __init__(self,D,v,be,ms):
        self.D=D;self.v=v;self.be=be;self.ms=ms
        self.nodes={};self.keys=[];self.res=[];self.links=[];self.queue=deque()
        self.section={};self.halt=None;self.seed=None
    def node(self,key):
        x=self.nodes.get(key)
        if x is None:
            x=len(self.keys);self.nodes[key]=x;self.keys.append(key);self.res.append({})
            self.links.append(set());self.queue.append(('new',x))
        return x
    def emit(self,x,out,why):
        if out not in self.res[x]:
            self.res[x][out]=why;self.queue.append(('out',x,out))
    def link(self,x,y,P,transform):
        k=(y,P,transform)
        if k not in self.links[x]:
            self.links[x].add(k)
            for out in tuple(self.res[x]):self.propagate(x,y,P,transform,out)
    def propagate(self,x,y,P,transform,out):
        p,a=out
        if y==-1:
            if p==3:self.halt=(transform[1],x,out)
            else:
                if p==0:a=self.D.pre1[a]
                elif p==2:a=self.D.pre1[self.D.pre1[a]]
                self.addsection(a,(transform[1],x,out))
        elif p==3 or not P:self.emit(y,out,('link',x,out,transform))
        else:
            z=self.node(('s',P,p,a))
            self.link(z,y,'',('compose',x,out,transform))
    def addsection(self,a,why=None):
        if a not in self.section:
            self.section[a]=why
            x=self.node(('e',self.D.pre0[a]));self.link(x,-1,'',('section',a))
    def expand(self,x):
        key=self.keys[x];D=self.D
        if key[0]=='s':
            _,P,p,a=key
            if not P:self.emit(x,(p,a),('directS',));return
            b=P[0];rest=P[1:]
            if p==0 or (p==2 and b=='0'):
                q=(1 if b=='0' else 2) if p==0 else 0
                w='1' if b=='0' else '0';j=D.word(w,a)
                if not rest:self.emit(x,(q,j),('directS',))
                else:self.link(self.node(('s',rest,q,j)),x,'',('scanDirect',w))
            elif p==2:self.link(self.node(('e',a)),x,'0'+rest,('scanC',))
            else:self.link(self.node(('e',D.word(b,a))),x,rest,('scanB',b))
            return
        _,a=key
        for p,inv in D.invs.items():
            for t in inv[a]:
                if p=='00':self.emit(x,(2,D.word('01',t)),('directE',p,t))
                elif p=='11':self.emit(x,(1,D.word('10',t)),('directE',p,t))
                elif p=='1011':self.emit(x,(3,0),('directE',p,t))
                elif p=='10100':self.emit(x,(2,D.word('01011',t)),('directE',p,t))
                elif p=='100' and self.v!=1:self.emit(x,(0 if self.v==0 else 1,D.word('101',t)),('directE',p,t))
                else:
                    P={'01':'01','10101':'00110','100':'110'}[p]
                    self.link(self.node(('e',t)),x,P,('wrap',p))
    def run(self,seed=1,wall=10):
        st=time.monotonic();n=0
        self.seed='11'+'01'*seed
        self.addsection(self.D.word(self.seed))
        while self.queue:
            a=self.queue.popleft();n+=1
            if a[0]=='new':self.expand(a[1])
            else:
                _,x,out=a
                for y,P,t in sorted(self.links[x],key=repr):self.propagate(x,y,P,t,out)
            if self.halt is not None:return 'halt',n
            if n%1024==0 and time.monotonic()-st>wall:return 'time',n
        return 'done',n
    def exact(self,key,w):
        w=w.rstrip('0')
        if len(w)>3000:raise OverflowError('witness too long')
        try:
            if key[0]=='e':p,u,n=self.be(w)
            else:
                _,P,p,a=key;p,u,n=self.ms(p,w,P)
            return p,u.rstrip('0')
        except ValueError:return (3,'')
    def abstract(self,o):
        p,w=o;return (p,0 if p==3 else self.D.word(w))
    def chooseword(self,key,written,childw):
        a=key[-1];D=self.D
        if childw.startswith(written) and D.word(childw[len(written):])==a:return childw[len(written):].rstrip('0')
        if written=='0' and not childw and D.word('')==a:return ''
        return D.rep[a]
    def getwitness(self,x,out):
        D=self.D;key=self.keys[x];why=self.res[x][out]
        if why[0]=='directE':
            _,p,t=why;w=(p+D.rep[t]).rstrip('0');o=self.exact(key,w)
            assert self.abstract(o)==out,(key,why,w,o,out)
            return w,o
        if why[0]=='directS':
            w=D.rep[key[-1]];o=self.exact(key,w)
            assert self.abstract(o)==out
            return w,o
        _,y,yo,transform=why
        yW=self.getwitness(y,yo)
        if yW[0]=='conflict':return yW
        yw,yout=yW
        if transform[0]=='compose':
            _,z,zo,tr=transform
            zW=self.getwitness(z,zo)
            if zW[0]=='conflict':return zW
            zw,zout=zW
            assert zout[0]!=3
            if tr[0]=='wrap':w=(tr[1]+zw).rstrip('0')
            elif tr[0]=='scanC':w=zw
            elif tr[0]=='scanB':w=self.chooseword(key,tr[1],zw)
            else:raise AssertionError(tr)
            if tr[0]=='scanB':
                real=(tr[1]+w).rstrip('0')
                rz=self.exact(self.keys[z],real)
                if self.abstract(rz)!=zo:return ('conflict',real,zw,'B-scan argument')
                zout=rz
            o=self.exact(key,w)
            if self.abstract(o)==out:return w,o
            if zout[1]!=yw and D.word(zout[1])==D.word(yw):
                return ('conflict',zout[1],yw,'continuation argument')
            if tr[0]=='scanB' and real!=zw:return ('conflict',real,zw,'B-scan argument')
            raise AssertionError((key,why,w,o,out,zout,yw,yout))
        tr=transform
        if tr[0]=='wrap':w=(tr[1]+yw).rstrip('0')
        elif tr[0]=='scanC':w=yw
        elif tr[0] in ('scanB','scanDirect'):w=self.chooseword(key,tr[1],yw)
        else:raise AssertionError(tr)
        o=self.exact(key,w)
        if self.abstract(o)==out:return w,o
        if tr[0] in ('scanB','scanDirect'):
            real=(tr[1]+w).rstrip('0')
            if real!=yw and D.word(real)==D.word(yw):
                return ('conflict',real,yw,'direct-scan argument')
        raise AssertionError((key,why,w,o,out,yw,yout))
    def counterexample(self):
        a,x,out=self.halt;path=[(a,x,out)]
        while self.section[a] is not None:
            a,x,out=self.section[a];path.append((a,x,out))
        w=self.seed
        for a,x,out in reversed(path):
            assert self.D.word(w)==a
            z=self.getwitness(x,out)
            if z[0]=='conflict':return z
            yw,yout=z
            real=('0'+w).rstrip('0');o=self.exact(self.keys[x],real)
            if self.abstract(o)!=out:return ('conflict',real,yw,'section argument')
            if o[0]==3:return ('realhalt',w)
            p,u=o;w=('1'+u if p==0 else '11'+u if p==2 else u).rstrip('0')
        raise AssertionError

def singleton_refine(D,w):
    s=w.rstrip('0')[::-1];k=len(s);dead=k+1
    def step(i,b):
        if i==0 and b==0:return 0
        if i<k and int(s[i])==b:return i+1
        return dead
    root=(D.empty,0);d={root:0};todo=deque([root]);pre=[[],[]]
    while todo:
        a,i=todo.popleft()
        for b in (0,1):
            t=((D.pre0 if b==0 else D.pre1)[a],step(i,b))
            if t not in d:d[t]=len(d);todo.append(t)
            pre[b].append(d[t])
    return DFA(*pre)

def learn(samples,pairs,seed=0,mode=0):
    edges=[[0,-1]];labels=[-1]
    def add(w):
        a=0
        for b in reversed(w.rstrip('0')):
            b=int(b)
            if edges[a][b]<0:
                edges[a][b]=len(edges);edges.append([-1,-1]);labels.append(-1)
            a=edges[a][b]
        return a
    for w,p,*_ in samples:
        a=add(w);p=3 if p==3 else (0 if mode==1 else p)
        if labels[a]>=0:assert labels[a]==p
        labels[a]=p
    constraints=[(add(w),add(z)) for w,z in pairs]
    parent=list(range(len(edges)))
    def find(a):
        while parent[a]!=a:a=parent[a]
        return a
    def merge(a,b):
        undo=[];todo=[(a,b)]
        def fail():
            for a,b,l,e in reversed(undo):parent[b]=b;labels[a]=l;edges[a]=e
            return False
        while todo:
            a,b=map(find,todo.pop())
            if a==b:continue
            if labels[a]>=0 and labels[b]>=0 and labels[a]!=labels[b]:return fail()
            undo.append((a,b,labels[a],edges[a][:]));parent[b]=a
            if labels[a]<0:labels[a]=labels[b]
            for i in range(2):
                x,y=edges[a][i],edges[b][i]
                if x<0:edges[a][i]=y
                elif y>=0:todo.append((x,y))
        if any(find(x)==find(y) for x,y in constraints):return fail()
        return True
    red=[0];rng=random.Random(seed)
    while True:
        rr=list(dict.fromkeys(find(a) for a in red));rs=set(rr)
        blue=sorted({find(e) for a in rr for e in edges[a] if e>=0 and find(e) not in rs})
        if not blue:break
        b=blue[0] if not seed else rng.choice(blue)
        if seed:rng.shuffle(rr)
        if not any(merge(a,b) for a in rr):red.append(b)
        red=list(dict.fromkeys(find(a) for a in red))
    root=find(0);seen={root:0};todo=deque([root]);pre=[[],[]]
    while todo:
        a=todo.popleft()
        for i in range(2):
            b=edges[a][i];b=find(b) if b>=0 else root
            if b not in seen:seen[b]=len(seen);todo.append(b)
            pre[i].append(seen[b])
    D=DFA(*pre)
    assert all(D.word(x)!=D.word(y) for x,y in pairs)
    return D

def refine(v,seed,rounds,wall,method,cap,flagged,samples,rand,mode):
    be,ms=exact_engine(v);D=structured(cap,flagged)
    pairs=[];st=time.monotonic();s=None
    for i in range(rounds):
        if time.monotonic()-st>wall:return 'time',i,pairs,s
        if method=='rpni':D=learn(samples,pairs,rand,mode)
        s=TraceSolver(D,v,be,ms);result,n=s.run(seed=seed,wall=15)
        if result!='halt':
            print(i,len(D.states),result,n,len(s.section),flush=True)
            return result,i,pairs,s
        try:z=s.counterexample()
        except (AssertionError,OverflowError,RecursionError) as e:
            print('witness error',i,len(D.states),str(e)[:200],flush=True)
            return 'witness error',i,pairs,s
        if z[0]!='conflict':print(z,flush=True);return z[0],i,pairs,s
        _,a,b,why=z
        assert D.word(a)==D.word(b) and a!=b
        pairs.append((a,b))
        if i%10==0:print(i,len(D.states),len(a),len(b),why,len(s.section),flush=True)
        if method=='monotone':
            D=singleton_refine(D,min([a,b],key=len))
            assert D.word(a)!=D.word(b)
    return 'rounds',rounds,pairs,s

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--variant',choices=['RA','LB','RD'],default='RD')
    p.add_argument('--seed',type=int,choices=[1,2],default=1)
    p.add_argument('--rounds',type=int,default=2000)
    p.add_argument('--wall',type=int,default=900)
    p.add_argument('--method',choices=['monotone','rpni'],default='monotone')
    p.add_argument('--cap',type=int,default=3);p.add_argument('--no-flags',action='store_true')
    p.add_argument('--samples');p.add_argument('--rand',type=int,default=0)
    p.add_argument('--mode',type=int,choices=[0,1],default=0)
    p.add_argument('--output',default='exit-model.json')
    a=p.parse_args();v=['RA','LB','RD'].index(a.variant)
    samples=json.load(open(a.samples)) if a.samples else []
    r,n,pairs,s=refine(v,a.seed,a.rounds,a.wall,a.method,a.cap,not a.no_flags,samples,a.rand,a.mode)
    print('RESULT',r,n,len(pairs),flush=True)
    if s is not None:
        data={'pre0':s.D.pre0,'pre1':s.D.pre1,'seed':a.seed,'v':v,'pairs':pairs,'r':r,
              'sections':list(s.section),'nodes':[[list(k),[[p,b] for p,b in o]] for k,o in zip(s.keys,s.res)]}
        with open(a.output,'w') as f:json.dump(data,f)
if __name__=='__main__':main()
