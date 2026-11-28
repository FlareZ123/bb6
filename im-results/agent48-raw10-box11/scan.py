from collections import defaultdict,Counter
from time import perf_counter
import json,sys
B1=[0,1,2,3,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24]

def discover(cs,limit):
    l=r=cur=q=x=0
    history=[]; seenR=defaultdict(list); seenL=defaultdict(list)
    for n in range(limit+1):
        for side,near,far,seen in [(1,r,l,seenR),(0,l,r,seenL)]:
            key=q,cur,near
            for i in reversed(seen[key]):
                px,pl,pr=history[i]
                if side:
                    if x<px: continue
                    k=px-min(px,*(p[0] for p in history[i:]))
                    if (l^pl)&((1<<k)-1)==0: return ('ray',True,i,n-i,k)
                else:
                    if x>px: continue
                    k=max(px,*(p[0] for p in history[i:]))-px
                    if (r^pr)&((1<<k)-1)==0: return ('ray',False,i,n-i,k)
            seen[key].append(n)
        s=2*q+cur; v=cs[s]
        if v==0: return ('halt',n)
        if v==25:
            if cs.count(25)==1:return ('last',n)
            return ('split',s,n)
        if n==limit: break
        history.append((x,l,r))
        v-=1; q=v//4; b=(v//2)%2
        if v%2: l=2*l+b; cur=r&1;r>>=1;x+=1
        else:r=2*r+b;cur=l&1;l>>=1;x-=1
    return ('open',n)

def branch(b,e,limit):
    cs=[8,25,11,b,17,13,11,25,e,25,25,25]
    out=[]; counts=Counter();mass=Counter();stack=[tuple(cs)]
    while stack:
        a=stack.pop(); w=discover(a,limit); typ=w[0];counts[typ]+=1
        if typ=='split':
            s=w[1]
            for v in range(24,-1,-1): stack.append(a[:s]+(v,)+a[s+1:])
        else:
            mass[typ]+=25**a.count(25);out.append((a,w))
    return counts,mass,out
if __name__=='__main__':
    e=int(sys.argv[1]) if len(sys.argv)>1 else 3
    limit=int(sys.argv[2]) if len(sys.argv)>2 else 200
    bs=map(int,sys.argv[3:]) if len(sys.argv)>3 else B1
    for b in bs:
        t=perf_counter();c,m,out=branch(b,e,limit)
        print(b,dict(c),dict(m),round(perf_counter()-t,2),flush=True)
        with open(f'e{e}b{b}.json','w') as f:json.dump(out,f,separators=(',',':'))
