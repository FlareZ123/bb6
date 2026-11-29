"""Exact nested protocol accelerator for F344.

Skips use finite token orbits, literal cycles, or the two ternary controllers.
A child protocol violation reconstructs the suspended parent and resumes with
its actual answer. All transition counts use arbitrary-precision integers.
"""
from functools import lru_cache
from dataclasses import dataclass
from cascade import phase,before,hx,word,Phase,overhead
from ternary_controller import block,T
import re,sys,os,subprocess

@lru_cache(maxsize=4096)
def tryphase(s,mode):
    if len(s)>12 or (mode=='D' and s[0]>=8):return None
    try:
        if mode=='D':return phase(s)
        # E protocol: every E child request returns F, no bit constraint.
        w=list(s);i=0;q='E';o=0;cost=0;calls=[];seen=set()
        while i>=0:
            if i==len(w):
                if q!='E':return None
                calls.append((tuple(w),cost));q='F';i-=1;o=3
            key=tuple(w),i,q,o
            if key in seen or len(seen)>100000:return None
            seen.add(key)
            b,q,d,t=block(w[i],q,o);w[i]=b;cost+=t;i+=d;o=0 if d==1 else 3
        if q!='F':return None
        return Phase(tuple(w),cost,calls)
    except ValueError:return None

@lru_cache(maxsize=4096)
def orbit(s,mode):
    """A finite prefix of abstract transitions; possible cycle start."""
    states=[];phases=[];a=s
    while a not in states and len(states)<256:
        states.append(a);p=tryphase(a,mode)
        if p is None:return tuple(states),tuple(phases),None
        phases.append(p);a=p.output
    if a not in states:return tuple(states)+(a,),tuple(phases),None
    return tuple(states),tuple(phases),states.index(a)

class Plan:
    def __init__(self,s,n,mode):
        self.states,self.ps,self.start=orbit(s,mode)
        self.k=len(self.ps)
        self.n=n if self.start is not None else min(n,self.k)
        self.cs=[0];self.ds=[0]
        for p in self.ps:
            self.cs.append(self.cs[-1]+p.cost);self.ds.append(self.ds[-1]+len(p.calls))
    def totals(self,n):
        assert 0<=n<=self.n
        if self.start is None or n<self.k:return self.cs[n],self.ds[n],self.states[n]
        a=self.start;cy=self.k-a;k,j=divmod(n-a,cy);z=a+j
        c=self.cs[a]+k*(self.cs[-1]-self.cs[a])+self.cs[z]-self.cs[a]
        d=self.ds[a]+k*(self.ds[-1]-self.ds[a])+self.ds[z]-self.ds[a]
        return c,d,self.states[z]
    def locate(self,childidx):
        """Zero-based child index. Parent index, within-parent index, cost, state."""
        l,r=0,self.n
        assert 0<=childidx<self.totals(r)[1]
        while l+1<r:
            m=(l+r)//2
            if self.totals(m)[1]<=childidx:l=m
            else:r=m
        c,d,s=self.totals(l);return l,childidx-d,c,s

@lru_cache(maxsize=200000)
def chunk(s,q,side):
    """First exit from a finite interval, with untouched outside tape."""
    if len(s)==1:
        b,q,d,t=block(s[0],q,0 if side==0 else 3)
        return (b,),q,d,t
    k=len(s)//2;parts=[s[:k],s[k:]];i=side;cost=0;seen=set()
    while 0<=i<2:
        key=parts[0],parts[1],i,q,side
        if key in seen:raise ValueError('literal interval cycle')
        if len(seen)>100000:raise ValueError('interval cycle search limit')
        seen.add(key)
        parts[i],q,d,t=chunk(parts[i],q,side);cost+=t;i+=d;side=0 if d==1 else 1
    return parts[0]+parts[1],q,d,cost

@dataclass
class Drive:
    good:int
    cost:int
    q:str
    failed:bool=False

class Machine:
    def __init__(self,segments):
        self.s=list(map(tuple,segments));self.raw=0;self.plans=0;self.exceptions=0
    def tape(self):return sum(self.s,())
    def rawrun(self,i,q,off=0,j=0):
        """Execute literal block steps in segment i; delegate child crossings."""
        s=list(self.s[i]);cost=0;steps=0
        if j==0 and off==0 and q=='D' and s[0]==4 and all(x==12 for x in s[1:]) and i+1<len(self.s):
            # D on 4C^m issues 3^m E requests and restores the prefix on success.
            r=self.drive(i+1,3**(len(s)-1),'E')
            if not r.failed:return 'C',r.cost+25*3**(len(s)-1)-13
            pre,c=before_e('Q',len(s),r.good);s=list(pre);cost=r.cost+c;q=r.q;j=len(s)-1;off=3
        while j>=0:
            if j==len(s):
                if i+1==len(self.s):s.append(0)
                else:
                    self.s[i]=tuple(s)
                    if q in ('D','E'):
                        r=self.drive(i+1,1,q);q=r.q;cost+=r.cost
                    else:q,t=self.rawrun(i+1,q);cost+=t
                    j-=1;off=3
            # Use a complete 16-block interval if entering at either edge.
            if len(s)>=16 and ((off==0 and j%16==0 and j+16<=len(s)) or (off==3 and j%16==15)):
                a=j if off==0 else j-15
                out,q,d,t=chunk(tuple(s[a:a+16]),q,0 if off==0 else 1)
                s[a:a+16]=out;cost+=t;j=a+16 if d==1 else a-1;off=0 if d==1 else 3
            else:
                b,q,d,t=block(s[j],q,off);s[j]=b;cost+=t;j+=d;off=0 if d==1 else 3
            steps+=1
            if steps>10000000:raise ValueError('local raw limit')
        if i+1==len(self.s):
            while len(s)>1 and s[-1]==0:s.pop()
        self.s[i]=tuple(s);self.raw+=steps
        return q,cost
    def drive(self,i,n,mode='D'):
        """At most n successful requests; execute first failing request exactly."""
        good=0;cost=0;seen={}
        while good<n:
            key=tuple(self.s[i:])
            if key in seen:
                a,c=seen[key];period=good-a
                if period:
                    k=(n-good)//period
                    if k:good+=k*period;cost+=k*(cost-c);continue
            elif len(seen)<100000:seen[key]=(good,cost)
            # D mode requires the child's first bit to be zero before A pairs.
            if i+1<len(self.s) and (mode=='E' or self.s[i+1][0]<8):
                p=Plan(self.s[i],n-good,mode)
                if p.n:
                    self.plans+=1
                    c,d,st=p.totals(p.n)
                    r=self.drive(i+1,d,mode)
                    if not r.failed:
                        self.s[i]=st;good+=p.n;cost+=c+r.cost;continue
                    j,k,c0,s0=p.locate(r.good);ph=tryphase(s0,mode);partial,pc=ph.calls[k]
                    self.s[i]=partial;cost+=c0+pc+r.cost;good+=j;self.exceptions+=1
                    q,t=self.rawrun(i,r.q,3,len(partial)-1);cost+=t
                    if q!='F' or (mode=='D' and self.s[i][0]>=8):return Drive(good,cost,q,True)
                    good+=1;continue
            q,t=self.rawrun(i,mode);cost+=t
            if q!='F' or (mode=='D' and self.s[i][0]>=8):return Drive(good,cost,q,True)
            good+=1
        return Drive(good,cost,'F')

def before_e(kind,k,j):
    """Before child E request j in C^k (P) or 4C^(k-1) (Q)."""
    assert k>=1 and 0<=j<3**(k-1)
    if k==1:return ((3,),4) if kind=='P' else ((11,),8)
    m=3**(k-2);p=25*m-17;z=p+4;cost=4 if kind=='P' else 8
    if j<m:lead,sub=3 if kind=='P' else 11,'P'
    elif j<2*m:lead,sub,j,cost=3 if kind=='P' else 11,'Q',j-m,cost+p+7
    else:lead,sub,j,cost=1 if kind=='P' else 9,'Q',j-2*m,cost+p+7+z+3
    w,c=before_e(sub,k-1,j);return (lead,)+w,cost+c

def partition(s):
    """D or E family tokens. The unparsed tail remains literal."""
    h=hx(s);m=re.match('0C+',h)
    if m:
        parts=[m[0]];h=h[len(m[0]):]
        while (m:=re.match('[B3]3*[02]C+',h)):
            parts.append(m[0]);h=h[len(m[0]):]
        if h:parts.append(h)
        return [word(p) for p in parts]
    cuts=[0]+[i for i,x in enumerate(s) if i and x in (1,5)]+[len(s)]
    return [s[a:b] for a,b in zip(cuts,cuts[1:])]

def reset(w,q,h,front,time,limit=1000000):
    if os.environ.get('F344_RESET'):
        raw=subprocess.check_output([os.environ['F344_RESET'],hx(w),q,str(h),str(front),str(time)],text=True)
        ss,nn,hh,tt=raw.split();return word(ss),int(nn),int(hh),int(tt)
    ones={front-4*i-o for i,b in enumerate(w) for o in range(4) if b>>(3-o)&1};hi=front;lo=front-4*len(w)+1
    for i in range(limit+1):
        if q=='B' and h>=hi and h not in ones:
            n=0
            while all(((h-4*n-o in ones)==bool(6>>(3-o)&1)) for o in range(4)):n+=1
            if n and h-4*n not in ones:
                s=[]
                for j in range(h-4*n,lo-1,-4):s.append(sum((j-o in ones)<<(3-o) for o in range(4)))
                if not s:s=[0]
                while len(s)>1 and s[-1]==0:s.pop()
                return tuple(s),n,h,time+i
        tr=T[ord(q)-65][h in ones]
        if tr is None:raise ValueError(('D1 in reset',time+i,h))
        b,d,q=tr
        if b:ones.add(h)
        else:ones.discard(h)
        h-=d;lo=min(lo,h);hi=max(hi,h)
    raise ValueError(('reset limit',time+limit,h,q))

def run(s,n,head,time,epochs):
    for epoch in range(epochs):
        assert n>=1 and s and s[0]<8
        print('FRONTIER',time,head,n,hx(s),flush=True)
        m=Machine(partition(s));N=3**(n-1);r=m.drive(0,N);s=m.tape()
        print('DRIVE',r,'raw',m.raw,'plans',m.plans,'exceptions',m.exceptions,flush=True)
        if r.failed:
            p,c=before('P',n,r.good);time+=r.cost+c
            print('EXCEPTION',time,head,n,r.good,r.q,hx(p),hx(s),flush=True)
            s,n,head,time=reset(p+s,r.q,head-4*n+1,head,time)
        else:
            time+=r.cost+overhead('P',n)+11;n+=1;head+=4

if __name__=='__main__':
    if len(sys.argv)==2:run(*reset((0,),'A',0,0,0),int(sys.argv[1]))
    elif len(sys.argv)==6:
        _,epochs,time,head,n,s=sys.argv
        run(word(s),int(n),int(head),int(time),int(epochs))
    else:raise SystemExit('usage: batched.py EPOCHS [TIME HEAD N SUFFIX]')
