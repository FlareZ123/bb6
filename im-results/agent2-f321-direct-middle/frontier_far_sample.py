"""Finite exploratory check, not a universal proof or Lean certificate.
Replicate compressed direct frontier and test all Far-to-small candidates.
"""
from functools import lru_cache

def records(k,e=1):
    m=24*k+21
    s=(m+6,1,168*k+176,e,m)
    out=[]
    while True:
        out.append(s)
        p,q,l,c,j=s
        assert ((q<<p)-l)%7==0
        T=((q<<p)-l)//7
        sig=(c==1 and l%8==0) or (c==2 and l%8==4)
        if not sig: break
        pred=[]
        for a in (1,2):
            for h in (j-1,j):
                B=(a+3)<<h
                if T+8<=4*B and 4*B+8<3*T:
                    pp=min(p-2,h)
                    pred.append((pp,(q<<(p-2-pp))+(7*(a+3)<<(h-pp)),l//4+7*(a+3+h),a,h))
        out.extend(pred)
        sigs=[t for t in pred if t[2]%8==(0 if t[3]==1 else 4)]
        if not sigs:break
        assert len(sigs)==1
        s=sigs[0]
    return set(out)

@lru_cache(None)
def va(n,x,y):
    if n<=0:return True
    return (y%2==0 and va(n-1,x+y//2+7,y//2)) or (x%4==0 and va(n-2,x//4,y+3*(x//4)+42))

if __name__ == "__main__":
    count=0
    survivors=[]
    for k in range(1,1001):
        for p,q,l,c,j in records(k):
            if l%4:continue
            Q=(q<<p)-l
            assert Q%7==0
            T=Q//7
            assert T%4==0
            n=min(128,p-4,(T//4).bit_length()-1-3)
            assert n>=0 and 2**(n+3)<=T//4
            count+=1
            if va(n,l//4,3*(l//4)+7*(3-c)):
                survivors.append((k,p,q,l,c,j,n))
    print(count,len(survivors),survivors)
