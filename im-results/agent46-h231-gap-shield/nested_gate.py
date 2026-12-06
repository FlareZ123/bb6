#!/usr/bin/env python3
"""Exact first nested-feedback gate detector (TerminalRepair.md).
Requires paired_return.py in the same directory. It stops at a nested A
terminal-feedback entry, not an alleged machine halt.

terminal_init(R) was independently compared to 5000 literal primitive
executions on prepared terminal roots (random seed231, 1..7 run blocks,
X exponents 2..9, even Y exponents chosen from the ordinary and terminal
classes). The unbounded correctness argument is in TerminalRepair.md.
"""
from collections import deque
from paired_return import paired, blocks, strip, unstrip

def terminal_init(R):
    """From B([],R) directly to first post-feedback B(L,XXY^6).
    Return (L,R',primitive_count), or None for an ordinary root.
    """
    k=2;i=0;C=3;L=[]
    if R and R[0][0]=='X':k+=R[0][1];i=1
    def D(k):
        if k==2:
            if L:L[-1]+=1
        else:
            L.extend([1]*(k-3));L.append(2)
    while i<len(R):
        a,m=R[i];assert a=='Y' and m%2==0 and m>0
        q,r=divmod(m,3);hasnext=i+1<len(R)
        if q:
            C+=2*k+9+15*(q-1);D(k);L.extend([2]*(q-1));k=3
        if r==1:C+=2*k+7;D(k);k=2
        if r==2:
            if hasnext:return None
            C+=2*k+15;D(k)
            # A3(2,4):13; A1(3,1):13; ATerm0(2):11; B2:4.
            # Restores exactly the left word produced by the final D_k.
            assert all(x in (1,2) for x in L)
            return tuple(L),(('X',2),('Y',6)),C+41
        i+=1
        if i<len(R):
            a,x=R[i];assert a=='X' and x>=2;k+=x;i+=1
    return None

def repair(R):
    """Return dict status ordinary, return, or nested.
    The nested record is the exact A(L,R) entry, not its later outcome.
    All clocks count successful primitive transitions from the B root.
    """
    z=terminal_init(R)
    if z is None:return dict(status='ordinary')
    W,R,C=z;L=list(W);R=deque(R);N=len(L);calls=0;ops=0
    def push(a,n):
        if R and R[0][0]==a:
            x,y=R.popleft();n+=y
        R.appendleft((a,n))
    while L:
        g=L.pop();ops+=1
        if g==1:push('Y',2);C+=2
        elif g==2:
            push('X',2);C+=4
            if L:L[-1]-=1
        elif g==3:
            if R and R[0][0]=='Y':
                a,n=R.popleft();assert n>=2 and n%2==0
                if n>2:R.appendleft((a,n-2))
                push('X',3);C+=16
            else:push('X',2);C+=14
        elif g==0:
            assert R and R[0][0]=='X' and R[0][1]>=2
            if L:L[-1]+=1
            C+=1;calls+=1
            z=paired(tuple(R))
            if z is None:
                return dict(status='nested',clock=C,left=tuple(L),right=tuple(R),
                            initial_gaps=N,operations=ops,paired_calls=calls)
            V,c=z;C+=c;R=deque(V)
        else:raise AssertionError(('repair invariant',g))
        assert ops<=N and calls<=N//2
    return dict(status='return',clock=C,right=tuple(R),initial_gaps=N,
                operations=ops,paired_calls=calls)

if __name__=='__main__':
    import argparse
    from paired_return import normal_step, digest
    p=argparse.ArgumentParser()
    p.add_argument('--roots',type=int,default=0,
                   help='advance authentic empty-B roots; stop at first nested feedback')
    p.add_argument('words',nargs='*',help='prepared token words X/Y')
    args=p.parse_args()
    for s in args.words:
        assert set(s)<=set('XY')
        print(repair(blocks(s)))
    if args.roots:
        S=strip((('Y',2),));C=3
        for root in range(1,args.roots+1):
            if root==args.roots:
                print('root',root,'clock',C,'sha256',digest(S),flush=True)
                break
            z=normal_step(S)
            if z is not None:
                S,c=z;C+=c;continue
            d=repair(unstrip(S))
            info={k:v for k,v in d.items() if k not in ('left','right')}
            print('terminal root',root,'absolute_entry_clock',C,info,flush=True)
            if d['status']=='nested':
                # Preserve exact gate rather than asserting adjacency or halt.
                import json
                with open('nested-entry.json','w') as f:
                    json.dump(dict(root=root,absolute_clock=C+d['clock'],**d),f)
                break
            assert d['status']=='return'
            S=strip(d['right']);C+=d['clock']
