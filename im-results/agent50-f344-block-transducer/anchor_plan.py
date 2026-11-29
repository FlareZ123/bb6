#!/usr/bin/env python3
"""Untrusted anchor plan generator. Read frontiers from anchor_frontier_scan.cpp.
All coordinates are physical addresses relative to the initial head."""
import sys,json
TABLE="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF"
LIMIT=251499091
def block_table():
    T={}
    for q in range(24):
        for b in range(16):
            x,y=divmod(q,4); z=b;c=0
            while 0<=y<4:
                w,d,p=TABLE[6*x+3*((z>>(3-y))&1):][:3]
                if w=='-':break
                z=(z&~(1<<(3-y)))|(int(w)<<(3-y))
                y+=1 if d=='L' else -1;x=ord(p)-65;c+=1
                assert c<=31
            else:
                T[q,b]=(4*x+(0 if y==4 else 3),1 if y==4 else -1,z,c);continue
            T[q,b]=None
    return T
T=block_table()
def G(s):
    q=12;i=0;c=0
    for _ in range(10000000):
        if i<0:return q==23 and s[0]<8,c,q
        if i>=len(s):s.append(0)
        tr=T[q,s[i]]
        if tr is None:return False,c,q
        q,d,s[i],k=tr;i+=d;c+=k
    raise RuntimeError("G cap")
def canon(s):
    s=list(s)
    while len(s)>1 and s[-1]==0:s.pop()
    return s
def p_cost(k):return 14 if k==1 else 69*3**(k-2)-9
def successful_calls(s,N):
    s=list(s);c=0
    for j in range(N):
        t=s[:];ok,k,q=G(t)
        if not ok:return j,s,c,q
        s=t;c+=k
    return N,s,c,None
def prefix(mode,n,J):
    # Controller-only replay. Successful G requests are discharged abstractly.
    budget=J;cut=n+3*mode;b=([3,3,0] if mode else [])+[6]*n+[1]
    q=4+mode;i=0;cost=0
    for _ in range(100000):
        if q==12 and i==cut:
            if budget==0:return q,i,b,cost
            budget-=1;i-=1;q=23;continue
        if 3*mode<=i<cut and q in (4,8,12):
            k=cut-i;typ=None
            if b[i:cut]==[6]*k and q in (4,12):typ="P" if q==4 else "Q"
            if b[i:cut]==[2]+[6]*(k-1) and q==8:typ="R"
            if typ:
                num=3**(k-1)*(2 if typ=="Q" else 1)
                if num<=budget:
                    p=p_cost(k)
                    cost+=p if typ=="P" else p-2 if typ=="R" else 25 if k==1 else 2*p-3
                    budget-=num;b[i]=2;i-=1;q=7;continue
        assert 0<=i<=cut
        q,d,b[i],k=T[q,b[i]];i+=d;cost+=k
    raise RuntimeError("controller cap")
def read_rows(path):
    rows=[]
    for line in open(path):
        t,h,m,n,s=line.split();rows.append((int(t),int(h),int(m),int(n),s))
    return rows
def main(path):
    rows=read_rows(path);lookup={(t,h,m,n):s for t,h,m,n,s in rows}
    candidates=[]
    for t,h,m,n,s in rows:
        if t>=LIMIT:continue
        N=3**(n-1+m);j,z,c,ret=successful_calls([int(x,16) for x in s],N)
        if j==N:
            overhead=(69*3**(n-1)+48 if m else 25 if n==1 else 69*3**(n-2)+2)
            end=t+c+overhead
            actual=lookup.get((end,h+4,m,n+1))
            if actual is None or canon(z)!=canon(int(x,16) for x in actual):
                raise AssertionError(("full mismatch",t,h,m,n,j,end,actual,z))
            rec=dict(kind="full",start=t,end=end,head=h,mode=m,n=n,initial=s,final="".join(format(x,"X") for x in z),calls=j)
        else:
            q,i,b,k=prefix(m,n,j);end=t+c+k
            rec=dict(kind="prefix",start=t,end=end,head=h,mode=m,n=n,initial=s,final="".join(format(x,"X") for x in z),calls=j,q=q,block=i,controller="".join(format(x,"X") for x in b[:-1]),return_control=ret)
        if end<=LIMIT and end>t:candidates.append(rec)
    # Weighted interval scheduling: maximize certified macro time on the anchor.
    # Every interval starts at a literal blank-root checkpoint. Gaps stay explicit.
    import bisect
    candidates.sort(key=lambda r:(r["end"],r["start"],r["mode"]))
    ends=[r["end"] for r in candidates]
    dp=[0];take=[]
    for i,r in enumerate(candidates):
        j=bisect.bisect_right(ends,r["start"],0,i)
        v=dp[j]+r["end"]-r["start"]
        take.append(j if v>dp[-1] else None);dp.append(max(v,dp[-1]))
    selected=[];i=len(candidates)
    while i:
        j=take[i-1]
        if j is None:i-=1
        else:selected.append(candidates[i-1]);i=j
    selected.reverse()
    gaps=[];t=0
    for r in selected:
        if r["start"]>t:gaps.append([t,r["start"]])
        t=r["end"]
    if t<LIMIT:gaps.append([t,LIMIT])
    assert sum(b-a for a,b in gaps)+dp[-1]==LIMIT
    out=dict(limit=LIMIT,frontier_rows=len(rows),candidates=len(candidates),macros=selected,gaps=gaps,primitive=sum(b-a for a,b in gaps))
    print(json.dumps(out,indent=2))
if __name__=="__main__":main(sys.argv[1])
