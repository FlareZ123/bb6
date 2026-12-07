#!/usr/bin/env python3
"""Reproduce the affine predecessor families, count residue unions exactly,
and emit a chunked sixth-gate Lean proof candidate.

The Python enumeration is not trusted by Lean: each child list and each
Ready obligation are checked separately by kernel decide in the emitted file.
"""
import argparse
from functools import lru_cache
from math import gcd, lcm, prod
from pathlib import Path

INITIAL = [(100,681,4,0,60),(100,687,4,3,60),
           (100,627,4,39,60),(100,741,4,48,60)]


def high_cut(D,C):
    h=2
    while 2*(C+D*(h+4)) >= 3**h:
        h+=1
    return h


def children(node):
    D,C,s,a,L=node
    assert pow(3,L,D)==1
    out=[]
    for h in range(high_cut(D,C)):
        p=3**h
        m=3*p+1
        mod=D*m
        g=pow(3,L,mod)
        upper=lcm(L,2*(h+1))*gcd(D,m)//L
        assert pow(g,upper,mod)==1
        if upper>1000000:
            raise ValueError("period enumeration exceeds cap")
        v=pow(3,a+s,mod)
        orbit={}
        for j in range(upper):
            if v in orbit:
                break
            orbit[v]=j
            v=v*g%mod
        period=len(orbit)
        for r in (1,2):
            Hr=h+3+(r==2)
            v=(C+D*(p*r+Hr))%mod
            if v in orbit:
                j=orbit[v]
                new=(mod,p*(3*C+D*(3*Hr-r)),s+h+1,a+L*j,L*period)
                assert pow(3,new[3]+new[2],new[0])==new[1]%new[0]
                out.append(new)
    return out


def generations(depth):
    levels=[INITIAL]
    for _ in range(depth):
        levels.append([c for f in levels[-1] for c in children(f)])
    return levels


def prime_powers(n):
    out=[]
    p=2
    while p*p<=n:
        q=1
        while n%p==0:
            n//=p
            q*=p
        if q>1:
            out.append(q)
        p+=1
    if n>1:
        out.append(n)
    return sorted(out,reverse=True)


def residue_union(families):
    classes=[]
    for a,m in sorted(set(f[-2:] for f in families),key=lambda x:(x[1],x[0])):
        if not any(m%mm==0 and a%mm==aa for aa,mm in classes):
            classes.append((a,m))
    L=lcm(*(m for a,m in classes))
    mods=prime_powers(L)
    constraints=tuple(tuple((a%gcd(m,q),gcd(m,q)) for q in mods)
                      for a,m in classes)

    @lru_cache(None)
    def count(i,ids):
        if not ids:
            return 0
        if any(all(m==1 for a,m in constraints[j][i:]) for j in ids):
            return prod(mods[i:])
        if i==len(mods):
            return 1
        group={}
        for x in range(mods[i]):
            nxt=tuple(j for j in ids if x%constraints[j][i][1]==constraints[j][i][0])
            group[nxt]=group.get(nxt,0)+1
        return sum(mult*count(i+1,nxt) for nxt,mult in group.items())

    return count(0,tuple(range(len(classes)))),L,len(classes)


def emit_sixth(levels):
    def family(n):
        return "⟨"+",".join(map(str,n))+"⟩"
    def ll(ns):
        return "["+",\n  ".join(map(family,ns))+"]"
    s="""import F119InverseTree
namespace F119InverseTree
open F119 F119AffineInverse F119AffineRoot F119ThirdArithmetic F119ThirdRoot
set_option maxHeartbeats 0
set_option maxRecDepth 100000

"""
    s+=f"theorem gen2_explicit : generation 2 = {ll(levels[2])} := by decide\n\n"
    for i,n in enumerate(levels[2]):
        s+=f"theorem children2_{i} : children ({family(n)} : Family) = {ll(children(n))} := by decide\n"
    s+=f"\ntheorem gen3_explicit : generation 3 = {ll(levels[3])} := by\n"
    s+="  change (generation 2).flatMap children = _\n  rw [gen2_explicit]\n"
    s+="  simp only [List.flatMap_cons, List.flatMap_nil, "+", ".join(f"children2_{i}" for i in range(len(levels[2])))+"]\n"
    s+="  all_goals rfl\n\n"
    for i,n in enumerate(levels[3]):
        s+=f"theorem ready3_{i} : Ready ({family(n)} : Family) 39 := by decide\n"
    s+="\ntheorem ready3_members : ∀ f ∈ generation 3, Ready f 39 := by\n  intro f hf\n  rw [gen3_explicit] at hf\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf\n  rcases hf with "+" | ".join(["rfl"]*len(levels[3]))+"\n"
    s+="".join(f"  · exact ready3_{i}\n" for i in range(len(levels[3])))
    s+="""
theorem ready_below_four {n : Nat} (hn : n<4) :
    ∀ f ∈ generation n, Ready f 39 := by
  by_cases h : n<3
  · exact ready_below_three h
  · have hn' : n=3 := by omega
    subst n
    exact ready3_members

theorem root_sixth_family {k : Nat} (hc : F119RootInverse2.secondClasses k)
    (hr : F119.MacroReach F119.start (3^k,1)) :
    ∃ f ∈ generation 4, ∃ x, Realizes f k x := by
  have hk12 := large_terminal_exponent hc hr
  have h3 := root_third_class hc hr
  unfold thirdClasses at h3
  have hk39 : 39≤k := by omega
  exact depth_realized (n:=4) hk39 (fun d hd => ready_below_four hd)
    (initial_realized hk12 hc hr)

def sixthClasses (k : Nat) : Prop :=
  thirdClasses k ∧ ∃ f ∈ generation 4, k%f.L=f.a

theorem root_halts_iff_sixth_classes : F119.Halts (.D 0 3 1) ↔
    ∃ k, sixthClasses k ∧ F119.MacroReach F119.start (3^k,1) := by
  rw [root_halts_iff_third_classes]
  constructor
  · rintro ⟨k,hk,hr⟩
    have hc : F119RootInverse2.secondClasses k := by
      unfold thirdClasses at hk
      unfold F119RootInverse2.secondClasses
      omega
    obtain ⟨f,hf,x,hrx⟩ := root_sixth_family hc hr
    exact ⟨k,⟨hk,f,hf,hrx.1⟩,hr⟩
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,hk.1,hr⟩

#print axioms root_halts_iff_sixth_classes
end F119InverseTree
"""
    return s


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",type=Path)
    a=p.parse_args()
    levels=generations(4)
    for i,fs in enumerate(levels):
        n,L,c=residue_union(fs)
        print(i+2,len(fs),c,n,L,n/L)
    if a.lean:
        a.lean.write_text(emit_sixth(levels))
