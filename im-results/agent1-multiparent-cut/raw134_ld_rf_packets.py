#!/usr/bin/env python3
"""Finite arbitrary-tail kernels for the Raw134 RF residue invariant."""
def tab(d):
    return "1RB 1LA 1RC 0LB 0RD --- 1RE".split()+[d]+ "0RF 1RF 1LD 1RA".split()
def run(t,n,q,L,R):
    for _ in range(n):
        assert L and L[0] in "01", ("opaque left read",q,L,R)
        m=t[2*q+int(L[0])]
        assert m!="---", ("C1 queried",q,L,R)
        w,di,z=m
        q=ord(z)-65
        if di=="R":
            assert R and R[0] in "01", ("opaque right read",q,L,R)
            L,R=R[0]+w+L[1:],R[1:]
        else:
            L,R=L[1:],w+R
    return q,L,R
def blank(t,n):
    ones=set();h=q=0
    for _ in range(n):
        m=t[2*q+(h in ones)]
        assert m!="---"
        if m[0]=="1":ones.add(h)
        else:ones.discard(h)
        h+=1 if m[1]=="R" else -1
        q=ord(m[2])-65
    assert q==2 and h not in ones
    assert ones=={h-i-1 for i,c in enumerate("11101011111") if c=="1"}
for d,entry,c1,c0 in [("1LA",85,3,11),("1LE",89,7,15),("1RA",87,5,13)]:
    t=tab(d);blank(t,entry)
    for r,o,k in [("11","1",c1),("0000","111",c0),("00011","1111",13)]:
        assert run(t,k,2,"0U",r+"V")== (1,"11U",o+"V")
    for r,l,o,k in [("0011","1","001",11),("00101","110","00",9),("001000","111010","",6)]:
        assert run(t,k,2,"0U",r+"V")== (2,"0"+l+"U",o+"V")
    assert run(t,1,1,"1U","V")== (1,"U","0V")
    assert run(t,1,1,"00U","0V")== (2,"01U","V")
    print(d,"blank marker and all fixed kernels PASS")
