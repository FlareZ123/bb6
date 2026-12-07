#!/usr/bin/env python3
"""Exact integer implementation of H117Extended.aStep using u=capacity+1.
No machine verdict is inferred from a failed arithmetic guard."""
import argparse
SEED = "AAAAAAZAAAAABABABAZZAZBABAZZBBBZZZB"
OFF = dict(H=0,P=2,Y=0,X=2,N=4)
def step(p,u,t):
    if p == 'H':
        if t in 'AB': return ('H' if t=='A' else 'P'), 2*u, 'A'
        if u < 3: return None
        return 'H',(u-1)//2, 'B' if u%2==0 else 'Z'
    if p == 'P':
        if u < 2: return None
        return dict(A='Y',B='X',Z='P')[t],u//2, 'B' if u%2 else 'Z'
    if p == 'Y':
        return dict(A='Y',B='X',Z='P')[t],2*u-1,'A'
    if p == 'X':
        if t == 'Z':
            if u < 2: return None
            return 'N',2*u-2,'A'
        return ('H' if t=='A' else 'P'),(u+1)//2,'B' if u%2==0 else 'Z'
    if t == 'A': return 'N',2*u,'A'
    if t == 'Z' and u < 2: return None
    b = int(t=='B')
    return 'N',(u+b)//2,'B' if (u+b)%2 else 'Z'

def scan(t):
    p,u='H',1
    trace=[(p,u)]
    out=[]
    h=hout=0
    for i,x in enumerate(t):
        nxt=step(p,u,x)
        if nxt is None: return None
        p,u,y=nxt
        out.append(y)
        trace.append((p,u))
        h += 1 if x=='A' else -1
        hout += 1 if y=='A' else -1
        assert hout == h+OFF[p]
    return trace,''.join(out)

def heights(t):
    h=0
    out=[0]
    for x in t:
        h += 1 if x=='A' else -1
        out.append(h)
    return out

def cycle(t):
    s=scan(t)
    if s is None: return None
    tr,out=s
    # Regular cycles have capacity seven before the three blank Zs.
    if tr[-1] != ('N',8): return None
    ext=scan(t+'ZZZ')
    assert ext is not None and ext[0][-1]==('N',1)
    assert ext[1] == out+'ZZZ'
    return out+'ZZZB'

def energy_test(t,tr):
    """Sufficient criterion in README, exact dyadic numerator/denominator."""
    a=len(t)-len(t.lstrip('A'))
    j=next((i for i,(p,u) in enumerate(tr) if p=='N'),None)
    if j is None: return False,None
    k=max(j,t.rfind('A')+1)
    hs=heights(t)
    H=max(hs[a:k],default=0)
    E=sum(1<<(H-h) for h in hs[a:k])
    D=1<<H
    ok=hs[-1]==-1 and t[-1]=='B' and all(h>=2 for h in hs[a:k]) and E*32<=D
    if ok:
        d=len(t)-k
        u=tr[k][1]
        W=sum((x=='B')<<i for i,x in enumerate(t[k:]))
        assert tr[k][0]=='N' and 'A' not in t[k:]
        assert 15*(1<<(d-1)) <= u <= 8*(1<<d)
        assert 8*(1<<d) <= u+W < 9*(1<<d)
    return ok,(a,k,hs[k],E,D)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--cycles',type=int,default=1500)
    args=parser.parse_args()
    t=SEED
    failed_energy=[]
    for i in range(args.cycles):
        s=scan(t)
        if s is None: raise SystemExit(f'blocked scan at {i}')
        tr,out=s
        nxt=cycle(t)
        if nxt is None: raise SystemExit(f'not a regular return at {i}: {tr[-1]}')
        ok,record=energy_test(t,tr)
        if not ok: failed_energy.append(i)
        assert len(nxt)==len(t)+4 and heights(nxt)[-1]==heights(t)[-1]
        if i in (0,10,20,50,100,200,500,1000,args.cycles-1):
            a,k,h,E,D=record
            print(i, 'lead',a,'len',len(t),'cut',k,'height',h,'energy',E/D,'criterion',ok)
        t=nxt
    print('successful regular returns',args.cycles,'energy exceptions',failed_energy)
    assert scan('AAZZB') is None  # nonnegative proper prefixes alone are insufficient
if __name__=='__main__': main()
