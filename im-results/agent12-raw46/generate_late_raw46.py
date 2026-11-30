#!/usr/bin/env python3
"""Source-exact Lean certificates for Raw46 C1=1LE late first-hole arrivals.

Adapted from agent8's generate_onerd_zipchunk.py. The tape simulation only
supplies witnesses; every chunk and the composition is kernel checked.
"""
from itertools import groupby
from pathlib import Path
import argparse

CASES = [
    ('1RB0LF1RC1RE0RD1LE1LD0LC1LA0RB0RE---',115674,11),
    ('1RB1LF1RC1RE0RD1LE1LD0LC1LA0RB1RB---',115248,11),
    ('1RB---1RC1RE0RD1LE1LD0LC1LF0RB1RB1LA',115248,1),
    ('1RB---1RC1RE0RD1LE1LD0LC1LF0RB0RF1LA',115258,1),
]
BOUND = 120000
CHUNK = 1000

def parse(code):
    return [None if code[i]=='-' else (bool(int(code[i])),code[i+1]=='R',ord(code[i+2])-65) for i in range(0,36,3)]

def b(x): return str(bool(x)).lower()

def compact(xs):
    if not xs: return '([] : List Bool)'
    out=[]; i=0
    # Greedily encode constant or alternating runs; use literal residual bits.
    while i<len(xs):
        j=i+1
        while j<len(xs) and xs[j]==xs[i]: j+=1
        k=i+1
        while k<len(xs) and xs[k]!=xs[k-1]: k+=1
        if j-i>=3:
            out.append(f'(List.replicate {j-i} {b(xs[i])})');i=j
        elif k-i>=6:
            n=(k-i)//2
            out.append(f'(List.flatten (List.replicate {n} [{b(xs[i])},{b(not xs[i])}]))');i+=2*n
        else:
            out.append('['+','.join(b(x) for x in xs[i:j])+']');i=j
    return '('+' ++ '.join(out)+')'

def snapshot(code,n):
    p=parse(code);q=h=0;l=[];r=[];ss=[(0,(q,h,l.copy(),r.copy()))]
    for i in range(1,n+1):
        slot=2*q+int(l[0] if l else False);m=p[slot]
        if m is None:raise ValueError(f'early query {i-1} {slot}')
        w,right,q=m
        if right:l=[r[0] if r else False,w]+l[1:];r=r[1:];h+=1
        else:l=l[1:];r=[w]+r;h-=1
        if i%CHUNK==0 or i==n:ss.append((i,(q,h,l.copy(),r.copy())))
    slot=2*q+int(l[0] if l else False)
    assert p[slot] is None and sum(x is None for x in p)==1
    return ss,slot

def generate(idx):
    code,n,expected=CASES[idx];ss,slot=snapshot(code,n);assert slot==expected
    ns=f'BB6.Agent12Raw46.Late{idx}';s=f'({slot//2},{b(slot%2)})'
    out=['import Raw46_1LeBase','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option autoImplicit false',f'namespace {ns}',
         'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6.Agent50TNFPilot',
         f'/-- {code}: literal one-hole cylinder. -/','def p : PartialMachine := fun s => match s.1.val,s.2 with']
    for i,m in enumerate(parse(code)):
        if m is not None:out.append(f'  | {i//2},{b(i%2)} => some (some ⟨{b(m[0])},{b(m[1])},{m[2]}⟩)')
    out.append('  | _,_ => none')
    for i,(t,(q,h,l,r)) in enumerate(ss[1:],1):
        prev='start' if i==1 else f'cfg{i-1}';dur=t-ss[i-1][0]
        out.append(f'def cfg{i} : Z := ⟨{q},{h},{compact(l)},{compact(r)}⟩')
        out.append(f'theorem segment{i} : zrun p {dur} {prev} = some cfg{i} := by rfl')
        if i==1:out.append(f'theorem prefix{i} : zrun p {t} start = some cfg{i} := segment{i}')
        else:out.append(f'theorem prefix{i} : zrun p {t} start = some cfg{i} := by\n  have H := BB6Coverage.Agent50Zipper.join prefix{i-1} segment{i}\n  simpa only [show {ss[i-1][0]}+{dur} = {t} by decide] using H')
    last=len(ss)-1
    out.extend([f'theorem query : zipQueryOK {BOUND} p {n} {s} = true := by\n  unfold zipQueryOK zipRead\n  rw [prefix{last}]\n  decide +kernel',
                f'theorem rest : restOK p {s} = true := by decide +kernel',
                'theorem firstOne : p initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel',
                '''theorem nohalt : weightedTNFNoAssignedHalt p := by
  intro x
  rcases x with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b <;> decide +kernel''',
                f'theorem checked : zipCheck {BOUND} p (.last {n} {s}) = true := by\n  exact (Bool.and_eq_true _ _).mpr ⟨query, rest⟩',
                f'theorem safe (m : Machine) (hm : compatible p m) : WeightedBound {BOUND} m :=\n  (certifiedZip {BOUND} p (.last {n} {s}) firstOne nohalt checked).sound m hm',
                f'theorem cover : Cover (WeightedBound {BOUND}) p := .leaf p safe',
                f'def witness : Machine := weightedTNFDefaultCompletion (refine p {s} none)',
                f'''theorem witness_halts : HaltsAfter witness {n} := by
  obtain ⟨hread,hhole,_⟩ := zipQueryOK_sound query
  have hm : compatible (refine p {s} none) witness := weightedTNFDefaultCompletion_compatible _
  cases hr : knownRun p {n} with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = {s} := by simpa [hr] using hread
    apply first_hole_halts p {n} c hr
    · simpa [hs] using hhole
    · simpa [hs] using hm''',
                'theorem witness_parent : compatible BB6.Agent1Raw46_1Le.parent witness := by\n  intro slot t ht\n  rcases slot with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b',
                *[f'  · have hp : BB6.Agent1Raw46_1Le.parent ({i//2},{b(i%2)}) = '+('none' if m is None else f'some (some ⟨{b(m[0])},{b(m[1])},{m[2]}⟩)')+' := by decide\n    rw [hp] at ht\n    '+('contradiction' if m is None else 'cases ht\n    decide') for i,m in enumerate(parse('1RB---1RC---0RD1LE1LD0LC------------'))],
                '''theorem not_bound7014 : ¬ Cover (WeightedBound 7014) BB6.Agent1Raw46_1Le.parent := by
  intro hc
  have hd : 0 ∈ delays (zeroNext witness) 0 := by decide
  have hv := hc.sound witness witness_parent _ 0 witness_halts hd
  omega''',
                f'#print axioms prefix{last}','#print axioms safe','#print axioms witness_halts','#print axioms not_bound7014',f'end {ns}'])
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--index',type=int,choices=range(len(CASES)),required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(generate(a.index))
