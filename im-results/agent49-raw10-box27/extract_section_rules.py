"""Extract exact finite section rewrites; sentinel = arbitrary untouched suffix."""
from collections import Counter
from generate_12v19_counters import s,step,U
from generate_12v19_conditional import OPEN

def trace(row,c,N):
    for t in range(N+1):
        yield t,c
        c=step(row,c)
        if c is None:return

def match(a,w):
    return w[:len(a)-1]==a[:-1] if a and a[-1]==-1 else w==a

def rewrite(a,b,w):
    if -1 in a:
        assert a[-1]==-1 and b[-1]==-1
        return b[:-1]+w[len(a)-1:]
    assert -1 not in b
    return b

def next_section(row,q,prefix,l,r,limit):
    for t,x in trace(row,s.Config(q,s.Tape.plain(l),s.Tape.plain(r)),limit):
        if t and x.q==q and x.l.fixed[0][:len(prefix)]==prefix:
            return t,x.l.fixed[0],x.r.fixed[0]
    return None

def discover(row,q,prefix,start,end):
    l,r=start;dt,L,R=end
    for n in range(len(l)+len(r)+1):
        for a in range(max(len(prefix),n-len(r)),min(n,len(l))+1):
            b=n-a
            for li in [l[:a]+U]+([l] if a==len(l) else []):
                for ri in [r[:b]+U]+([r] if b==len(r) else []):
                    v=next_section(row,q,prefix,li,ri,dt)
                    if v is None or v[0]!=dt:continue
                    _,lo,ro=v
                    if (-1 in li)!=(-1 in lo) or (-1 in ri)!=(-1 in ro):continue
                    if rewrite(li,lo,l)==L and rewrite(ri,ro,r)==R:
                        return li,ri,dt,lo,ro
    raise RuntimeError('no exact rewrite')

def sample(row,q,prefix,steps):
    rules=Counter();last=None
    for t,c in trace(row,s.Config(0),steps):
        l,r=c.l.fixed[0],c.r.fixed[0]
        if c.q!=q or l[:len(prefix)]!=prefix:continue
        if last:
            tt,ll,rr=last;dt=t-tt
            for rule in rules:
                a,b,k,x,y=rule
                if k==dt and match(a,ll) and match(b,rr) and rewrite(a,x,ll)==l and rewrite(b,y,rr)==r:
                    rules[rule]+=1;break
            else:
                if dt<=300 and len(ll)+len(rr)<500:
                    rule=discover(row,q,prefix,(ll,rr),(dt,l,r));rules[rule]+=1
                    print('rule',rule,flush=True)
        last=t,l,r
    return rules
if __name__=='__main__':
    for row,q,p in [(OPEN[0],0,(1,1)),(OPEN[1],1,(1,0))]:
        print('row',row,flush=True)
        rules=sample(row,q,p,30000)
        print('summary',len(rules),sum(rules.values()),flush=True)
