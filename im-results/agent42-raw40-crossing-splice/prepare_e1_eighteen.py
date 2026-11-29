#!/usr/bin/env python3
"""Regenerate eighteen Raw40 E1=0RE child source closures plus exact witnesses.
Only the resulting Lean proofs, not the generator, certify the bounds."""
import json, os
from pathlib import Path
from prepare_e1_child import prepare, ROOT

CHILDREN = ["0LA","0LB","0LE","0RB","0RC","0RD","0RE","0RF","1LA","1LB","1LC","1LE","1LF","1RB","1RC","1RD","1RE","1RF"]
def emit_exact(family, child):
    spec = json.loads((ROOT / f'e1-{family}-{child}-discovery.json').read_text())
    assert not spec['unresolved']
    w = spec.get('attainment',spec['witness'])
    B = spec.get('bound',spec['baseBound'])
    n,d = w['n'],w['delay']
    assert n+1+d == B
    moves = [w['table'].replace('_','')[i:i+3] for i in range(0,36,3)]
    assert len(moves)==12
    # Assign any unused zero-transition slots along the attainment path.
    state=0
    for q in w['delayPath']:
        if moves[2*q]=='---':
            moves[2*q]='0R'+chr(65+state)
        assert moves[2*q][0]=='0' and ord(moves[2*q][2])-65==state
        state=q
    def bits(xs): return '['+','.join('true' if x else 'false' for x in xs)+']'
    def zipper(q,h,l,r): return f'⟨{q},({h}),{bits(l)},{bits(r)}⟩'
    q,h,l,r=0,0,[],[]
    cuts=[]
    for i in range(n):
        a=moves[2*q+(l[0] if l else 0)]
        assert a not in ('---','HHH'), (i,a)
        wbit=int(a[0]); q=ord(a[2])-65
        if a[1]=='R':
            l=[r[0] if r else 0,wbit]+l[1:];r=r[1:];h+=1
        else:
            l=l[1:];r=[wbit]+r;h-=1
        if (i+1)%512==0 or i+1==n:
            cuts.append((i+1,zipper(q,h,l,r)))
    assert moves[2*q+(l[0] if l else 0)]=='HHH'
    mod=f'Raw40A{family}E1{child}'
    ns='BB6.Agent19Raw40.'+mod
    rows=[]
    for i,a in enumerate(moves):
        if a not in ('---','HHH'):
            rows.append(f'  | {i//2},{str(bool(i%2)).lower()} => some ⟨{str(a[0]=="1").lower()},{str(a[1]=="R").lower()},{ord(a[2])-65}⟩')
    src=f'''import {mod}All
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def witness : Machine := fun s =>
  match s.1.val,s.2 with
'''+chr(10).join(rows)+'''
  | _,_ => none

theorem witness_compatible : compatible p witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : p (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl

def witnessPartial : PartialMachine := fun s => some (witness s)
theorem witnessPartial_compatible : compatible witnessPartial witness := by
  intro s t h; cases h; rfl
'''
    old='start';step=0;join=None
    for j,(at,z) in enumerate(cuts):
        nm='witnessEnd' if at==n else f'witnessZ{j}'
        tr=f'witnessT{j}'
        src+=f'def {nm} : Z := {z}\ntheorem {tr} : zrun witnessPartial {at-step} {old} = some {nm} := by rfl\n'
        join=tr if join is None else f'(join {join} {tr})'
        old=nm;step=at
    src+=f'''
theorem witnessTrace : zrun witnessPartial {n} start = some witnessEnd := by
  exact {join}
theorem witness_halts : HaltsAfter witness {n} := by
  have h := zrun_sound witnessPartial witness witnessPartial_compatible {n} start witnessEnd witnessTrace
  rw [start_embed] at h
  constructor
  · rw [h]; rfl
  · rw [show {n}+1={n}+1 by rfl,run_append,h]; rfl
theorem witness_delay : {d} ∈ delays (zeroNext witness) 0 := by decide

theorem exact_weighted : (∀ m, compatible p m → WeightedBound {B} m) ∧
    ∀ B' < {B}, ∃ m, compatible p m ∧ ¬ WeightedBound B' m := by
  refine ⟨all, ?_⟩
  intro B' hB
  refine ⟨witness, witness_compatible, ?_⟩
  intro hb
  have h := hb {n} {d} witness_halts witness_delay
  omega

#print axioms exact_weighted
end {ns}
'''
    (ROOT / f'{mod}Exact.lean').write_text(src)

if __name__ == '__main__':
    os.environ.setdefault('RAW40_MAX_REC_DEPTH','1000000')
    for child in CHILDREN:
        prepare('0RE',child)
        emit_exact('0RE',child)
