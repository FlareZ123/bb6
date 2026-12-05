#!/usr/bin/env python3
"""Row58 recurrence candidate tests. These finite checks are not a proof."""
T="1RB0RC1RC0LB0RD1RE1LB0RF1LD1RA---1LE"
P="000"+"1"*7
def A(k,Y): return P*k+"0"*11+"1"*7+"00"+"111"+"000"+"111"+Y
def H(k,Y): return P*k+"0"*11+"1"*7+"0"*6+"111"+"0"+"111"+Y
def run(q,L,R,t):
    L=list(map(int,L))[::-1]; R=list(map(int,R))[::-1]
    for _ in range(t):
        b=L.pop() if L else 0
        a=T[3*(2*q+b):3*(2*q+b)+3]
        assert a!="---"
        w=int(a[0]);q=ord(a[2])-65
        if a[1]=="R": L.extend([w,R.pop() if R else 0])
        else: R.append(w)
    return q,"".join(map(str,L[::-1])).rstrip("0"),"".join(map(str,R[::-1])).rstrip("0")
if __name__=="__main__":
    Y0="011111110111111111110011111110001111111000111"
    assert run(0,"","",6739)==(1,"",A(5,Y0))
    ys=["","0","1","1010011","0"*20+"1","1"*30,"01111111"+"0"*5+"1"]
    for k in range(1,21):
        for Y in ys:
            assert run(1,"",A(k,Y),232*k+526)==(1,"",H(k+1,Y).rstrip("0"))
            assert run(1,"",H(k,Y),232*k+504)==(1,"",A(k+1,"0111"+Y).rstrip("0"))
    print("authentic seed and 280 finite return checks passed")
