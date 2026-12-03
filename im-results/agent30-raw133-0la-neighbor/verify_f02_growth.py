"""Diagnostic for the exact F02 B1-hole growth induction; not the proof."""
T="1RB0LF1RC---0RD0RE1LE1RC0LA0LD1LA0LC"
P="10"
def run(c,n):
    q,l,r=c
    for _ in range(n):
        a=int(l[0]) if l else 0
        m=T[6*q+3*a:6*q+3*a+3]
        assert m!="---", ("hole",q,l,r)
        w,d,s=m
        q=ord(s)-65
        if d=="R":
            l=(r[:1] or "0")+w+l[1:]
            r=r[1:]
        else:
            l=l[1:]
            r=w+r
    return q,l,r
def S(n):
    return 0,"","0"+P*n+"0"+"1"*(3*n//2)
assert run((0,"",""),10)==S(1)
for n in range(1,51):
    k,r=divmod(n,2)
    a=2*n-k-1
    c=run(S(n),4*n+2)
    assert c==(2,"0"+"1"*(2*n+2),"1"*(3*n//2))
    for i in range(k):
        c=run(c,8*i+9)
        assert c==(2,"0"+"1"*(2*n+1-i),P*(2*i+2)+"1"*(3*n//2-3*i-3))
    c=run(c,4*n+7)
    assert c==(0,"0"+"1"*a,"00"+P*n+"01")
    for j in range(a):
        c=run(c,4*n+9)
        assert c==(0,"0"+"1"*(a-1-j),"00"+P*n+"0"+"1"*(j+2))
    assert run(c,4*n+10)==S(n+1)
    cost=8*n+10+4*k*k+5*k+(a+1)*(4*n+9)
    assert run(S(n),cost)==S(n+1)
print("50 section returns, all constituent phases, and exact costs checked")
