#!/usr/bin/env python3
"""Join independently checked five-hole E0 cylinders, retaining exact residuals.
Branch IDs encode write*12 + right*6 + target; no branch is inferred closed
from search results. The generated Lean checker validates every table and cut.
"""
import argparse
from pathlib import Path

CYCLES = {
    '0LE': {0:(3,8,False,3),1:(14,1,False,-2),2:(9,1,False,-1),3:(8,1,False,-2),4:(7,1,False,-1),7:(16,1,False,0),8:(9,1,False,1),9:(8,1,False,0),14:(11,1,False,-1),15:(8,1,False,-2),16:(7,1,False,-1),19:(3,9,False,3),20:(13,1,False,-1),21:(11,1,False,-1)},
    '1LA': {1:(16,1,False,-2),2:(6,3,False,0),3:(11,1,False,-1),8:(17,1,False,-1),9:(13,1,False,-1),14:(6,3,False,0),15:(11,1,False,-1),20:(3,9,False,3),21:(4,5,False,2)},
    '0RE': {1:(16,1,False,0),2:(9,1,False,1),3:(8,1,False,0),4:(7,1,False,1),9:(10,1,False,2),14:(11,1,False,1),15:(8,1,False,0),16:(7,1,False,1),21:(17,1,False,3)},
    '1RA': {1:(17,1,False,-1),2:(0,13,True,0),3:(0,14,True,0),8:(0,10,True,0),9:(3,8,False,3),15:(6,4,True,0),19:(6,9,True,0),20:(0,10,True,0),21:(0,11,True,0)},
    '1LE': {1:(16,1,False,-2),2:(9,1,False,-1),3:(8,1,False,-2),4:(7,1,False,-1),8:(6,2,False,0),9:(10,1,False,0),14:(11,1,False,-1),15:(8,1,False,-2),16:(7,1,False,-1),21:(5,3,False,1)},
    '1RE': {2:(6,2,True,0),3:(10,1,False,0),9:(14,1,False,0),15:(10,1,False,0),21:(9,7,True,1)},
}

def generate(mv, branches):
    selected=set(branches); cycles=CYCLES[mv]
    cut=4 if mv in ('1RA','1LA') else 5
    allowed={k for k in range(24) if k%6<=cut}
    assert len(selected)==len(branches) and selected <= allowed-cycles.keys()
    name='Raw46Packed'+mv+'Join'
    ns='BB6.Agent12Raw46Packed'+mv
    base='BB6.Agent1Raw46_'+mv.title()
    imports=[f'import R46{mv}K{k}Root' for k in sorted(selected)]
    imports += [f'import Raw46_{mv.title()}Base','import Raw131Adapter']
    cuts=[]
    for k in range(24):
        if k in selected:
            r=f'BB6.Agent12Packed.R46{mv}K{k}'
            cuts.append(f'.bounded {r}.parent 120000 {r}.safe')
        elif k in cycles:
            e,n,r,b=cycles[k]; cuts.append(f'.closed (.cycle {e} {n} {str(r).lower()} ({b}))')
        else: cuts.append('.unresolved')
    rest=allowed-selected-cycles.keys()
    count=len(rest)
    mass=sum((6-cut if k%6==cut else 1)*25**5 for k in rest)
    steps,slot=(8,'(1,true)') if mv in ('1RA','1LA') else (7,'(4,false)')
    support=f'{base}.parent_support'
    support4=''
    if mv=='1RA':
        support='parentSupport4'
        support4=f'''theorem parentSupport4 : TNFSupport {base}.parent 4 := by
  simpa [{base}.parent, BB6.Agent12Raw46.child] using
    (refine_support BB6.Agent12Raw46.parent (2,true) ⟨true,true,0⟩ 4 4 BB6.Agent12Raw46.parent_support
      (by decide) (by decide) (by decide))
'''

    code='\n'.join(imports)+f'''

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot

{support4}
def cut : Cut := .split {steps} {slot} (byCutMove [
  '''+',\n  '.join(cuts)+f'''])

def frontier := residuals {base}.parent {cut} cut

theorem checked : check 120000 {base}.parent {cut} cut = true := by decide
theorem frontier_count : frontier.length = {count} := by decide
theorem frontier_mass : openMass 6 {cut} cut = {mass} := by decide

theorem refine (T : Nat) (hT : 120000 ≤ T)
    (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible {base}.parent m) : WeightedBound T m := by
  exact bound_of_residuals 120000 T {base}.parent {cut} cut hT (by decide)
    {support} {base}.parent_root {base}.parent_nohalt checked hrest m
    ({base}.compatible_quotient_of_compatible _ m hm)

#print axioms refine
'''
    if count==0:
        code+=f'''
theorem frontier_empty : frontier = [] := by decide

theorem safe (m : Machine) (hm : compatible {base}.parent m) : WeightedBound 120000 m := by
  apply refine 120000 (by decide) _ m hm
  intro e he
  rw [frontier_empty] at he
  simp at he

theorem cover : Cover (WeightedBound 120000) {base}.parent := .leaf _ safe
#check cover
#print axioms cover
'''
    return name,code+f'\nend {ns}\n'

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('mv',choices=CYCLES); p.add_argument('out',type=Path); p.add_argument('branches',nargs='*',type=int); a=p.parse_args()
    name,code=generate(a.mv,a.branches); a.out.mkdir(parents=True,exist_ok=True); (a.out/(name+'.lean')).write_text(code)
