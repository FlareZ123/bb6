#!/usr/bin/env python3
"""Generate checked Lean cuts for Raw30 from the untrusted preorder stream."""
import sys
from pathlib import Path
src=Path(sys.argv[1]); out=Path(sys.argv[2]); out.mkdir(parents=True,exist_ok=True)
lines=iter(src.read_text().splitlines())
B=1000
root='1RB---1RC---0RD---1LB---------------'

def read(expected):
    table,*v=next(lines).split(); cut,t,n,s,e,k,r,b=map(int,v)
    assert (table,cut)==expected
    if t==0: return '.unresolved'
    if t==2: return f'.closed (.cycle {e} {k} {str(bool(r)).lower()} ({b}))'
    if t==3: return f'.state {n}'
    slot=f'({s//2},{str(bool(s%2)).lower()})'
    if t==1:return f'.closed (.last {n} {slot})'
    assert t==4 and table[3*s:3*s+3]=='---'
    kids=['.unresolved']*24
    for q in range(min(cut,5)+1):
        for w in range(2):
            for r in range(2):
                i=12*w+6*r+q
                a=f'{w}{"R" if r else "L"}{chr(65+q)}'
                child=table[:3*s]+a+table[3*s+3:]
                kids[i]=read((child,max(cut,q+1)))
    return (n,slot,kids)

def render(t):
    if isinstance(t,str):return t
    n,slot,kids=t
    return f'.split {n} {slot} (byCutMove [\n'+',\n'.join(map(render,kids))+'])'

def mass(t,holes,cut):
    if isinstance(t,str):return 25**holes if t=='.unresolved' else 0
    return sum((6-cut if q==cut else 1)*mass(t[2][12*w+6*r+q],holes-1,max(cut,q+1)) for q in range(min(cut,5)+1) for w in range(2) for r in range(2))

def count(t,cut):
    if isinstance(t,str):return int(t=='.unresolved')
    return sum(count(t[2][12*w+6*r+q],max(cut,q+1)) for q in range(min(cut,5)+1) for w in range(2) for r in range(2))

n,slot,kids=read((root,4)); assert (n,slot)==(5,'(2,true)'); assert next(lines,None) is None
header='''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
'''
valid=[]
for i,t in enumerate(kids):
    q,w,r=i%6,i//12,(i%12)//6
    if q>4:continue
    valid.append(i)
    mv=f'⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩'; cut=max(4,q+1)
    text='import Raw30Base\n'+header+f'def kid{i:02} : Cut := '+render(t)+'\n'
    text+=f'theorem checked{i:02} : check {B} (child {mv}) {cut} kid{i:02} = true := by decide\n'
    text+=f'theorem count{i:02} : (residuals (child {mv}) {cut} kid{i:02}).length = {count(t,cut)} := by decide\n'
    text+=f'theorem mass{i:02} : openMass 7 {cut} kid{i:02} = {mass(t,7,cut)} := by decide\n'
    text+='end BB6.Agent32Raw30\n'
    (out/f'Raw30Kid{i:02}.lean').write_text(text)

# Generate final aggregation (separate decision proofs by branch).
tree=(n,slot,kids)
s=''.join(f'import Raw30Kid{i:02}\n' for i in valid)+'import Raw131Adapter\n'+header
s+='def kids : Move → Cut := byCutMove ['+','.join(f'kid{i:02}' if i in valid else '.unresolved' for i in range(24))+']\n'
s+='''theorem kids_checked (mv : Move) (hv : mv.next.val ≤ 4) :
    check 1000 (child mv) (nextCut 4 mv) (kids mv) = true := by
  rcases mv with ⟨w,r,q⟩
  change q.val ≤ 4 at hv
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
'''
s+=''.join(f'  · exact checked{i:02}\n' for q in range(5) for i in (q,q+6,q+12,q+18))
s+='''def parentCut : Cut := .split 5 (2,true) kids
theorem parent_checked : check 1000 parent 4 parentCut = true := by
  change (BB6.Agent10ZipAudit.zipQueryOK 1000 parent 5 (2,true) &&
    BB6.Agent31ThreeHole.allMoves (fun mv =>
      if mv.next.val ≤ 4 then check 1000 (child mv) (nextCut 4 mv) (kids mv) else true)) = true
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  by_cases h : mv.next.val ≤ 4
  · simp [h,kids_checked mv h]
  · simp [h]
def frontier := residuals parent 4 parentCut
'''
s+=f'theorem frontier_count : frontier.length = {count(tree,4)} := by decide\n'
s+=f'theorem frontier_mass : openMass 8 4 parentCut = {mass(tree,8,4)} := by decide\n'
s+='''theorem parent_refinement (T : Nat) (hT : 1000 ≤ T)
    (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible parent m) : WeightedBound T m :=
  bound_of_residuals 1000 T parent 4 parentCut hT (by decide) parent_support
    parent_root parent_nohalt parent_checked hrest m (compatible_quotient m hm)
#print axioms parent_refinement
#print axioms frontier_count
#print axioms frontier_mass
end BB6.Agent32Raw30
'''
(out/'Raw30.lean').write_text(s)
print('residual count',count(tree,4),'open mass',mass(tree,8,4))
