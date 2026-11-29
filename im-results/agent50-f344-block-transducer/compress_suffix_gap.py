#!/usr/bin/env python3
"""Compress a finite F344 bridge using exact controller calls and reusable local gaps.
The complete primitive endpoint is independently checked, not merely its pump window.
The generated plan is an untrusted witness, for later kernel-checked composition.
"""
import argparse,bisect,collections,json
from pathlib import Path
from anchor_plan import TABLE,canon,successful_calls,prefix

def unpack_input(path):
    width,h,q,k,bits=Path(path).read_text().split()
    width,h,q,k=map(int,(width,h,q,k))
    assert len(bits)==width and set(bits)<={'0','1'} and 0<=q<6 and 0<=h<width and k>0
    return width,h,q,k,bits

def packed(q,h,a):
    lo=min(a|{h});hi=max(a|{h})
    return dict(q=q,h=h,lo=lo,bits=''.join('1' if i in a else '0' for i in range(lo,hi+1)))

def ones(top,word):
    return {top-4*i-o for i,b in enumerate(word) for o in range(4) if int(b,16)&(8>>o)}

def plan(rows,limit):
    lookup={(t,h,m,n):s for t,h,m,n,s in rows}
    assert len(lookup)==len(rows)
    candidates=[]
    for t,h,m,n,s in rows:
        if t>=limit:continue
        N=3**(n-1+m);j,z,c,ret=successful_calls([int(x,16) for x in s],N)
        final=''.join(format(x,'X') for x in z)
        if j==N:
            overhead=(69*3**(n-1)+48 if m else 25 if n==1 else 69*3**(n-2)+2)
            end=t+c+overhead
            if end>limit:continue
            actual=lookup.get((end,h+4,m,n+1))
            assert actual is not None and canon(z)==canon(int(x,16) for x in actual),(t,h,m,n,end,actual)
            r=dict(kind='full',start=t,end=end,head=h,mode=m,n=n,initial=s,final=final,calls=j)
        else:
            q,i,b,k=prefix(m,n,j);end=t+c+k
            r=dict(kind='prefix',start=t,end=end,head=h,mode=m,n=n,initial=s,final=final,calls=j,q=q,block=i,controller=''.join(format(x,'X') for x in b[:-1]),return_control=ret)
        if t<end<=limit:candidates.append(r)
    candidates.sort(key=lambda r:(r['end'],r['start'],r['mode']))
    ends=[r['end'] for r in candidates];dp=[0];take=[]
    for i,r in enumerate(candidates):
        j=bisect.bisect_right(ends,r['start'],0,i);v=dp[j]+r['end']-r['start']
        take.append(j if v>dp[-1] else None);dp.append(max(v,dp[-1]))
    selected=[];i=len(candidates)
    while i:
        j=take[i-1]
        if j is None:i-=1
        else:selected.append(candidates[i-1]);i=j
    selected.reverse()
    return selected,len(candidates),dp[-1]

def replay_gap(q,h,a,k):
    oldq,oldh=q,h;old=a.copy();lo=hi=h
    for _ in range(k):
        i=6*q+3*(h in a);w,d,p=TABLE[i:i+3];assert w!='-'
        if w=='1':a.add(h)
        else:a.discard(h)
        h+=1 if d=='R' else -1;q=ord(p)-65;lo=min(lo,h);hi=max(hi,h)
    # Power-of-two extension allows reuse of the existing HierBlock checker.
    n=1<<(hi-lo).bit_length()
    mask=lambda s:{x for x in s if lo<=x<lo+n}
    assert old-mask(old)==a-mask(a)
    bits=lambda s:''.join('1' if i in s else '0' for i in range(lo,lo+n))
    summary=(oldq,oldh-lo,bits(old),q,h-lo,bits(a),k)
    return q,h,a,lo,summary

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('frontiers',type=Path);ap.add_argument('endpoint',type=Path);ap.add_argument('output',type=Path)
    args=ap.parse_args();width,origin,q,limit,initial=unpack_input(args.input)
    ew,eh,eq,ek,final=unpack_input(args.endpoint);assert (ew,ek)==(width,limit)
    rows=[]
    for line in args.frontiers.read_text().splitlines():
        t,h,m,n,s=line.split();rows.append((int(t),int(h),int(m),int(n),s))
    selected,nc,covered=plan(rows,limit)
    h=t=0;a={i-origin for i,b in enumerate(initial) if b=='1'}
    start=packed(q,h,a);gaps=[];unique={};summaries=[]
    def direct(end):
        nonlocal q,h,a,t
        if end==t:return
        assert end>t
        before=packed(q,h,a);q,h,a,lo,key=replay_gap(q,h,a,end-t);after=packed(q,h,a)
        idx=unique.get(key)
        if idx is None:idx=len(summaries);unique[key]=idx;summaries.append(list(key))
        gaps.append(dict(start=t,end=end,before=before,after=after,lo=lo,summary=idx));t=end
    for r in selected:
        direct(r['start'])
        assert q==1 and h==r['head']
        m,n=r['mode'],r['n'];top=h+m;assert a==ones(top,'330'*m+'6'*n+r['initial'])
        if r['kind']=='full':h+=4;a=ones(h+m,'330'*m+'6'*(n+1)+r['final'])
        else:q=r['q']//4;h=top-4*r['block']-r['q']%4;a=ones(top,r['controller']+r['final'])
        t=r['end']
    direct(limit)
    assert (q,h,a)==(eq,eh-origin,{i-origin for i,b in enumerate(final) if b=='1'})
    assert sum(r['end']-r['start'] for r in gaps)==limit-covered
    out=dict(limit=limit,start=start,finish=packed(q,h,a),frontier_rows=len(rows),candidates=nc,macros=selected,gaps=gaps,summaries=summaries,primitive=limit-covered)
    args.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(f"frontiers={len(rows)} candidates={nc} macros={len(selected)} kinds={dict(collections.Counter(r['kind'] for r in selected))} calls={sum(r['calls'] for r in selected)} gaps={len(gaps)} direct_steps={limit-covered} distinct_gaps={len(summaries)} distinct_steps={sum(s[-1] for s in summaries)} max_width={max(map(lambda s:len(s[2]),summaries),default=0)}")
if __name__=='__main__':main()
