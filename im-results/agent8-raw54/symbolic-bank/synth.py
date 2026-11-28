from __future__ import annotations
import itertools, json, sys, collections, functools, time
from pathlib import Path

# Symbolic bits are '0'/'1'; '*P' is P^k; L,R are opaque tails.
def bits(s): return tuple(s)
def word(s): return ''.join(s)
def decode(code):
    return tuple(None if x=='---' else (x[0], x[1]=='R', ord(x[2])-65) for x in (code.replace('_','')[i:i+3] for i in range(0,36,3)))
def step(p,z):
    q,l,r=z
    b=l[0] if l else '0'
    if b not in ('0','1'): return None
    mv=p[2*q+int(b)]
    if mv is None: return None
    w,d,q1=mv; l=l[1:]
    if d:
        br=r[0] if r else '0'
        if br not in ('0','1'): return None
        return (q1,(br,w)+l,r[1:])
    return (q1,l,(w,)+r)
def evalword(w,k):
    return tuple(b for a in w for b in (a[1:]*k if a.startswith('*') else a))
def evaluate(z,k): return z[0],evalword(z[1],k),evalword(z[2],k)
def nxt(z):
    return z[0], *(tuple(b for a in w for b in ((*a[1:],a) if a.startswith('*') else (a,))) for w in z[1:])
def prefix(w):
    return next((i for i,b in enumerate(w) if b not in ('0','1')),len(w))

def single_patterns(a,b,c,maxblock=64):
    n=len(b)-len(a)
    if n<0 or n>maxblock or len(c)-len(b)!=n:return []
    if n==0:return [a] if a==b==c else []
    # enumerate positions; most are equivalent rotations but exact positions matter
    out=[]
    for i in range(len(a)+1):
        if a[:i]!=b[:i] or a[i:]!=b[i+n:]: continue
        block=b[i:i+n]
        if c!=a[:i]+block*2+a[i:]:continue
        out.append(a[:i]+('*'+word(block),)+a[i:])
    return out

# Infer two independently located insertions by an ordered alignment.
def double_patterns(a,b,c,maxblock=40,limit=32):
    n=len(b)-len(a)
    if n<2 or n>maxblock or len(c)-len(b)!=n:return []
    out=[]
    common=0
    while common<len(a) and a[common]==b[common]==c[common]:common+=1
    for i in range(common,-1,-1):
        for x in range(1,n):
            B=b[i:i+x]
            if c[i:i+2*x]!=B*2:continue
            for j in range(i,len(a)+1):
                if a[i:j]!=b[i+x:j+x] or a[i:j]!=c[i+2*x:j+2*x]:break
                C=b[j+x:j+n]
                if c[j+2*x:j+2*n]!=C*2:continue
                if b[j+n:]!=a[j:] or c[j+2*n:]!=a[j:]:continue
                out.append(a[:i]+('*'+word(B),)+a[i:j]+('*'+word(C),)+a[j:])
                if len(out)>=limit:return out
    return out

def patterns(a,b,c,twoblocks=False):
    out=single_patterns(a,b,c)
    if not out and twoblocks: out=double_patterns(a,b,c)
    return out

class Prover:
    def __init__(self,p):self.p=p; self.transfers={}; self.calls=0
    def transfers_for(self,q,right,lp,rp,I):
        key=q,right,lp,rp,I
        if key in self.transfers:return self.transfers[key]
        src=(q,lp+('L',),rp+I+('R',)) if right else (q,lp+I+('L',),rp+('R',))
        z=src;out=[];seen=set()
        for n in range(1,201):
            z=step(self.p,z)
            if z is None or z in seen:break
            seen.add(z)
            if z[0]!=q:continue
            l,r=z[1:]
            if right:
                if r==rp+('R',) and l[:len(lp)]==lp and l[-1:]==('L',):
                    O=l[len(lp):-1]
                    if O and all(b in ('0','1') for b in O):out.append((n,O))
            else:
                if l==lp+('L',) and r[:len(rp)]==rp and r[-1:]==('R',):
                    O=r[len(rp):-1]
                    if O and all(b in ('0','1') for b in O):out.append((n,O))
            if len(l)+len(r)>256:break
        self.transfers[key]=out
        return out
    def sweeps(self,z,remainingSlope):
        q,l,r=z; il,ir=prefix(l),prefix(r)
        for right in (False,True):
            ix,other=(ir,il) if right else (il,ir)
            w=l if not right else r
            if ix>=len(w) or ix>20 or not w[ix].startswith('*'):continue
            I=bits(w[ix][1:]);
            for j in range(min(other,20)+1):
                lp,rp=(l[:j],r[:ix]) if right else (l[:ix],r[:j])
                ls,rs=(l[j:],r[ix+1:]) if right else (l[ix+1:],r[j:])
                for n,O in self.transfers_for(q,right,lp,rp,I):
                    if n>remainingSlope:continue
                    dest=(q,lp+('*'+word(O),)+ls,rp+rs) if right else (q,lp+ls,rp+('*'+word(O),)+rs)
                    yield dest,n,('sweep',right,q,lp,rp,I,O,ls,rs,n)
    def cuts(self,z):
        q,l,r=z
        for right,w,other in [(False,l,r),(True,r,l)]:
            for i,a in enumerate(w):
                if not a.startswith('*'):continue
                B=a[1:]
                if i and w[i-1]==B[-1]:
                    b=B[-1];P=B[:-1];pre=w[:i-1];suf=w[i+1:];w1=pre+('*'+b+P,b)+suf
                    yield (q,other,w1) if right else (q,w1,other),('cut',right,False,q,pre,suf,bits(P),b,other)
                if i+1<len(w) and w[i+1]==B[0]:
                    b=B[0];P=B[1:];pre=w[:i];suf=w[i+2:];w1=pre+(b,'*'+P+b)+suf
                    yield (q,other,w1) if right else (q,w1,other),('cut',right,True,q,pre,suf,bits(P),b,other)
    def prove(self,z,t0,t1,t2,trace,budget=2500):
        goal=nxt(z); base=t1-t0; slope=(t2-t1)-base
        if base<=0 or slope<0:return None
        # For every symbolic phase, both concrete instantiations must match
        # the already observed primitive trace at the predicted clock.
        stack=[(z,0,0,())];seen=set(); count=0
        while stack:
            cur,b,s,phases=stack.pop();key=cur,b,s
            if key in seen:continue
            seen.add(key);count+=1
            if count>budget:return None
            if b==base and s==slope and cur==goal:return phases
            if b>base or s>slope:continue
            if evaluate(cur,0)!=trace[t0+b] or evaluate(cur,1)!=trace[t1+b+s]:continue
            self.calls+=1
            # Visit ordinary steps first; backtrack to zero-parameter sweeps
            # and rotations at the closest blocked symbolic read.
            candidates=[]
            for dst,phase in self.cuts(cur):candidates.append((dst,b,s,phases+(phase,)))
            for dst,n,phase in self.sweeps(cur,slope-s):candidates.append((dst,b,s+n,phases+(phase,)))
            dst=step(self.p,cur)
            if dst is not None and b<base:
                if phases and phases[-1][0]=='bridge':
                    candidates.append((dst,b+1,s,phases[:-1]+(('bridge',phases[-1][1]+1),)))
                else:candidates.append((dst,b+1,s,phases+(('bridge',1),)))
            stack.extend(candidates)
        return None

def discovery(code,steps=8000,twoblocks=False,maxtries=120):
    p=decode(code);z=(0,(),());trace=[z]; history=collections.defaultdict(collections.deque); tried=set();prover=Prover(p);attempts=0
    # keep distinct actual configurations for each phase fingerprint; history
    # uses multiple short prefixes to avoid requiring a particular head position.
    for t in range(1,steps+1):
        z=step(p,z)
        if z is None:return {'haltQuery':t-1}
        trace.append(z)
        q,l,r=z
        if max(len(l),len(r))>400:break
        key=(q,l[:4],r[:4],l[-3:],r[-3:])
        h=history[key]
        # Try two earlier occurrences with equal componentwise length delta.
        if attempts<maxtries:
            bylen={ (len(trace[u][1]),len(trace[u][2])):u for u in h }
            for t1 in reversed(h):
                _,l1,r1=trace[t1];dl=len(l)-len(l1);dr=len(r)-len(r1)
                if dl<0 or dr<0 or dl+dr==0 or dl+dr>48:continue
                t0=bylen.get((len(l1)-dl,len(r1)-dr))
                if t0 is None or t0>=t1:continue
                if t-t1<t1-t0 or t1-t0>1500:continue
                _,l0,r0=trace[t0]
                for L,R in itertools.product(patterns(l0,l1,l,twoblocks),patterns(r0,r1,r,twoblocks)):
                    initial=(q,L,R)
                    shape=(initial,t1-t0,t-2*t1+t0)
                    if shape in tried:continue
                    tried.add(shape);attempts+=1
                    result=prover.prove(initial,t0,t1,t,trace)
                    if result is not None:return {'entry':t0,'initial':initial,'phases':result,'base':t1-t0,'slope':t-2*t1+t0,'attempts':attempts}
                    if attempts>=maxtries:break
                if attempts>=maxtries:break
        if h and trace[h[-1]]==z:continue
        h.append(t)
        if len(h)>64:h.popleft()
    return {'attempts':attempts,'searched':len(trace)-1,'symbolicStates':prover.calls}

def main():
    from concurrent.futures import ProcessPoolExecutor
    roster=Path(sys.argv[1]).read_text().splitlines();out=Path(sys.argv[2]); steps=int(sys.argv[3]) if len(sys.argv)>3 else 8000
    twoblocks='--double' in sys.argv
    done={json.loads(line)['id'] for line in out.read_text().splitlines()} if out.exists() else set()
    args=[(i,x,steps,twoblocks) for i,x in enumerate(roster) if i not in done]
    with out.open('a') as f,ProcessPoolExecutor(max_workers=4) as pool:
        for item in pool.map(work,args):
            f.write(json.dumps(item,separators=(',',':'))+'\n');f.flush();print(item['id'], 'PROVED-CANDIDATE' if 'phases' in item else item,flush=True)
def work(args):
    i,c,s,d=args; return {'id':i,'table':c,**discovery(c,s,d)}
if __name__=='__main__':main()
