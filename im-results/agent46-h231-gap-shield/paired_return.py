#!/usr/bin/env python3
"""H231 counted boundary / paired-return model. No finite replay proves nonhalt.

Run: python3 paired_return.py --roots 11803
For the first 11803 empty-B roots (root 1 is the 3-move initialization),
the sixth terminal-feedback entry is root 11802 at 874896328 moves;
its next empty-B root is 11803 at 1109372293 moves.
See CountedSweep.md and PairedReturn.md for arbitrary-context derivations.
"""
from itertools import groupby
import argparse, hashlib

def blocks(s):
    return tuple((a, len(list(g))) for a,g in groupby(s))

def expand(R):
    return ''.join(a*n for a,n in R)

def stable(m,L,R):
    """One exact counted stable step, L gaps far-to-near, R token string.
    EXIT at B gap4 is a domain exit, NOT a halt.
    """
    if m == 'B':
        if not L:
            n,U,V,c,tag=stable('A',(),'XX'+R)
            return n,U,V,c+3,'Bempty/'+tag
        g=L[-1]; U=L[:-1]
        if g>=5:
            n,U,V,c,tag=stable('A',U+(g-4,),'XX'+R)
            return n,U,V,c+3,'Bhigh/'+tag
        if g==0:
            assert R.startswith('XX')
            return 'A',U[:-1]+(U[-1]+1,) if U else U,R,1,'B0'
        if g==1:return 'B',U,'YY'+R,2,'B1'
        if g==2:
            assert not U or U[-1]>=1
            return 'B',U[:-1]+(U[-1]-1,) if U else U,'XX'+R,4,'B2'
        if g==3:
            assert not R.startswith('Y') or R.startswith('YY')
            return 'B',U,('XXX'+R[2:] if R.startswith('YY') else 'XX'+R),16 if R.startswith('YY') else 14,'B3'
        return None,L,R,0,'EXIT'
    k=len(R)-len(R.lstrip('X'));assert k>=2
    RR=R[k:];y=len(RR)-len(RR.lstrip('Y'));W=RR[y:]
    def upd():
        if k==2:return L[:-1]+(L[-1]+1,) if L else L
        return L+(1,)*(k-3)+(2,)
    if y==0:return 'B',L,'Y'*(2*k+2),4*k+3,'ATerm0'
    if y>=3:return 'A',upd(),'XXX'+'Y'*(y-3)+W,2*k+9,'A3'
    if y==1:return 'A',upd(),'XX'+W,2*k+7,'A1'
    if W:
        assert W.startswith('XX')
        return 'B',L,'Y'*(2*k)+'X'+W,4*k+11,'A2'
    return 'A',upd(),'XXYYYY',2*k+15,'ATerm2'

def paired(R,virtual=False):
    """Complete paired sweep on all-even right runs, with arbitrary positive
    left context if virtual=False. Return exact new right word, clock, or
    None for the terminal-feedback branch. The left context is unchanged.
    virtual=True starts B(empty,R) via the algebraic virtual A(empty,XXR).
    """
    out=[]
    def emit(a,n):
        if not n:return
        if out and out[-1][0]==a:out[-1]=(a,out[-1][1]+n)
        else:out.append((a,n))
    k=2 if virtual else 0;i=0;C=3 if virtual else 0
    if R and R[0][0]=='X':k+=R[0][1];i=1
    assert k>=2
    while i<len(R):
        a,m=R[i];assert a=='Y' and m%2==0 and m>0
        q,r=divmod(m,3);hasnext=i+1<len(R)
        if r==2 and not hasnext:return None
        e=q+(r==1);h=e//2
        if e:
            assert e%2==0
            if k==2:
                assert not out
                emit('X',2)
                for _ in range(h-1):emit('Y',2);emit('X',2)
                C+=4+6*(h-1)
            else:
                emit('Y',2*(k-3))
                for _ in range(h):emit('Y',2);emit('X',2)
                C+=2*(k-3)+6*h
        if q:C+=2*k+9+15*(q-1);k=3
        if r==1:C+=2*k+7;k=2
        if r==2:
            C+=4*k+11;emit('Y',2*k);emit('X',1)
            for a,n in R[i+1:]:emit(a,n)
            return tuple(out),C
        i+=1
        if i<len(R):
            a,x=R[i];assert a=='X' and x>=2
            k+=x;i+=1
    C+=4*k+3;emit('Y',2*k+2)
    return tuple(out),C

P=(('X',2),('Y',4))

def strip(R):
    i=0;lead=False
    if R and R[0]==('Y',4):lead=True;i=1
    n=0
    while R[i:i+2]==P:n+=1;i+=2
    return lead,n,R[i:]

def unstrip(S):
    lead,n,T=S
    return ((('Y',4),) if lead else ())+P*n+T

def normal_step(S):
    """Strip arbitrary common P-prefix exactly, retaining its count and phase.
    A preceding P supplies the same +2 effective k as the virtual root.
    A full P costs 38 primitive moves; the optional leading Y4 costs 30.
    """
    lead,n,T=S
    if not T:
        # Rare degenerate empty tail; use direct run map.
        z=paired(unstrip(S),True)
        return None if z is None else (strip(z[0]),z[1])
    z=paired(T,True)
    if z is None:return None
    U,c=z
    if lead or n:
        assert T[0][0]=='X' and U[0][0]=='Y'
        flag,kk,V=strip((('X',2),)+U)
        assert not flag
        return (not lead,n-int(not lead)+kk,V),c+38*n+30*lead
    return strip(U),c

def terminal_return(S):
    """Exact fallback, accelerated by arbitrary-left paired returns.
    This may take arbitrarily long or exit the no-adjacency domain.
    It does not claim that every terminal feedback returns safely.
    """
    m,L,R='B',(),expand(unstrip(S));C=0;steps=0
    while True:
        if m=='A':
            RR=blocks(R)
            z=paired(RR) if all(a!='Y' or n%2==0 for a,n in RR) else None
            if z is not None:
                U,c=z;m,R='B',expand(U);C+=c;steps+=1
                if not L:return strip(U),C,steps
                continue
        m,L,R,c,tag=stable(m,L,R);C+=c;steps+=1
        if m is None:raise RuntimeError(('EXIT (not halt)',C,L[-20:],R[:80]))
        if m=='B' and not L:return strip(blocks(R)),C,steps

def digest(S):
    return hashlib.sha256(expand(unstrip(S)).encode()).hexdigest()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--roots',type=int,default=128)
    p.add_argument('--report-every',type=int,default=1000)
    args=p.parse_args()
    S=strip((('Y',2),));C=3
    for root in range(1,args.roots+1):
        if root==args.roots:
            print('root',root,'clock',C,'prefix',S[:2],'tail_runs',len(S[2]),'sha256',digest(S),flush=True);break
        z=normal_step(S)
        if z is None:
            print('terminal entry',root,'clock',C,'prefix',S[:2],'tail_runs',len(S[2]),'sha256',digest(S),flush=True)
            S,c,steps=terminal_return(S);C+=c
            print('terminal return',root+1,'clock',C,'accelerated_steps',steps,'sha256',digest(S),flush=True)
        else:S,c=z;C+=c
        if args.report_every and root%args.report_every==0:
            print('ordinary',root+1,'clock',C,'prefix',S[:2],'tail_runs',len(S[2]),flush=True)
if __name__=='__main__':main()
