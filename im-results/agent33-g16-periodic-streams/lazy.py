"""Lazy hierarchical acceleration of the G16 common stack orbit.
Integer arithmetic only. Experimental implementation, not a proof checker.
Run: python lazy.py 43
"""
from time import perf_counter

class Periodic:
    def __init__(self,start,period,cycle):
        assert period>0 and all(0<e[0]<=period for e in cycle)
        self.boundary=start; self.period=period; self.cycle=cycle; self.i=0
        self.active=sum(e[1] for e in cycle)
    def next(self):
        if not self.cycle: return None
        dt,k,v=self.cycle[self.i]; t=self.boundary+dt
        self.i+=1
        if self.i==len(self.cycle):
            self.i=0; self.boundary+=self.period
        return t,k,v

def trans(x,kind,v):
    if not kind:return x+v,None
    r=x+v
    if r%2==0:
        y=r//2+2;return y,(1,y-4)
    y=(r+9)//2;return y,(0,y-3)

class Level:
    __slots__=('lower','birth','initial','x','depth','periodic','seen','buffer','processed','emitted','start_boundary')
    def __init__(self,lower,birth,x,depth):
        self.lower=lower;self.birth=birth;self.initial=x;self.x=x;self.depth=depth
        self.periodic=None;self.seen={};self.buffer=[];self.processed=0;self.emitted=0;self.start_boundary=None
    def next(self):
        if self.periodic is not None:return self.periodic.next()
        while True:
            p=self.lower.periodic if isinstance(self.lower,Level) else self.lower
            if p is not None:
                if not p.active:
                    self.periodic=Periodic(p.boundary,p.period,[]);self.lower=None;self.seen.clear();self.buffer=[]
                    return None
                if p.i==0:
                    b=p.boundary
                    if self.x in self.seen:
                        old,i=self.seen[self.x]
                        if b<=old:raise RuntimeError('duplicate boundary')
                        cycle=[(t-old,k,v) for t,k,v in self.buffer[i:]]
                        self.periodic=Periodic(b,b-old,cycle)
                        print('CYCLE',self.depth,'birth',self.birth,'start',old,'period',b-old,'events',len(cycle),'active',self.periodic.active,'processed',self.processed,flush=True)
                        self.lower=None;self.seen.clear();self.buffer=[]
                        return self.periodic.next()
                    self.seen[self.x]=(b,len(self.buffer))
            e=self.lower.next()
            if e is None:
                self.periodic=Periodic(max(self.birth,0),1,[]);self.lower=None;self.seen.clear();self.buffer=[]
                return None
            t,k,v=e
            assert t>self.birth
            self.processed+=1
            self.x,o=trans(self.x,k,v)
            if o is not None:
                e=(t,*o);self.emitted+=1
                if self.seen:self.buffer.append(e)
                return e

def top_values(P):
    q=P+2; k=(q&-q).bit_length()-1
    if q>>k==1:return None
    out=[]
    for _ in range(k):
        out.append(P//2+1);P=P//2-1
    out.extend([(P+1)//2+3,(P+1)//2]);return out

def run(limit=43):
    import resource
    start=perf_counter();s=Level(Periodic(0,1,[(1,1,2)]),0,9,0)
    top=10;t=0;m=2
    for j in range(limit):
        while True:
            if s.periodic is not None and not s.periodic.active:
                print('TRAP',j,m,t,'level',s.depth,flush=True);return
            e=s.next()
            if e is None:print('TRAP',j,m,t,'level',s.depth,flush=True);return
            te,kind,v=e
            assert te>t
            if kind==0:top+=v
            else:P=top+v+2;t=te;break
        q=P+2;k=(q&-q).bit_length()-1
        print('TOP',j+1,'t',t,'m',m,'P',P,'v2',k,'odd',q>>k,'seconds',round(perf_counter()-start,4),'rss_kb',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        vals=top_values(P)
        if vals is None:print('HALT',t,P);return
        top=vals[-1]
        for x in vals[:-1]:s=Level(s,t,x,s.depth+1)
        m+=len(vals)-1
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 43)
