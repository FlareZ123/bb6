"""Clocked F126 odd-wide reduction and independent primitive checks.

The source proof is F126OddWide.lean.  The conditions are sufficient, not
necessary for a section, and failure of this acceleration is not halting.
"""
from section_exact import section, step, tape
import argparse
import json
import sys
sys.set_int_max_str_digits(0)

def wide(w):
    """Input [3,9+4*q+2*r,x,g,z,...], x even >=4, g>=4, r in {0,1}."""
    if len(w) < 5:
        return None
    y,h,x,g,z,*rest = w
    if y != 3 or h < 9 or h % 2 != 1 or x < 4 or x % 2 or g < 4:
        return None
    q,r = divmod((h-9)//2,2)
    Y = 20+6*q
    H = Y-3
    t = 151+108*q+15*q*(q-1)+5*Y+5*x+(13 if r else 7)
    if r:
        out = [3,H,6,x-2,6+z]+rest if g==4 else [3,H,6,x-2,6,g-4,z]+rest
    else:
        out = [3,H,x+8+z]+rest if g==4 else [3,H,x+8,g-4,z]+rest
    return t,out

def literal(w,t):
    c = (0,(0,)+tape(w),())
    for _ in range(t):
        c = step(c)
        assert c is not None
    return c

def check():
    count=0
    for q in range(8):
        for r in range(2):
            for m in range(8):
                for suffix in ([4,7,5,4],[6,7,5,4],[9,6,2,4],[13,8]):
                    w=[3,9+4*q+2*r,4+2*m]+list(suffix)
                    t,out=wide(w)
                    assert literal(w,t)==(0,(0,)+tape(out),()),(w,t,out)
                    count+=1
    return count

def orbit(N):
    w=[3,2,6];clock=40;fast=0;longest=0;streak=0;first=None;exits={}
    for i in range(N):
        ans=wide(w)
        if ans is None:
            if streak:
                k='end' if len(w)<5 else ('odd-x' if w[2]%2 else 'gap-'+str(min(w[3],4)))
                exits[k]=exits.get(k,0)+1
            streak=0
            ans=section(w,True)
            if ans is None:
                raise RuntimeError(('outside section system',i,w))
        else:
            if first is None:first=(i,w.copy())
            streak+=1;fast+=1;longest=max(longest,streak)
        t,w=ans;clock+=t
    return dict(iterations=N,wide_macros=fast,longest_consecutive_wide=longest,
                first_wide=first,exit_categories=exits,clock_digits=len(str(clock)),run_count=len(w))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--iterations',type=int,default=30000)
    a=a.parse_args()
    print('literal checks:',check())
    print(json.dumps(orbit(a.iterations),indent=2))
