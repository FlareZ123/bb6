#!/usr/bin/env python3
"""Generate kernel-checkable Raw17 five-hole cuts from scanner TSV and FAR roster."""
from pathlib import Path
from collections import Counter
import sys

def read(lines, expected, roster, used):
    table, *values = next(lines).split()
    cut, typ, n, slot, entry, period, right, boundary = map(int, values)
    assert (table, cut) == expected, ((table, cut), expected)
    if typ == 0:
        name = roster[table]
        used[table] += 1
        return f'.bounded {name} 1000 {name}Bound'
    if typ == 2:
        return f'.closed (.cycle {entry} {period} {str(bool(right)).lower()} ({boundary}))'
    if typ == 3:
        return f'.state {n}'
    st = f'({slot//2},{str(bool(slot%2)).lower()})'
    if typ == 1:
        return f'.closed (.last {n} {st})'
    assert typ == 4 and table[3*slot:3*slot+3] == '---'
    kids = ['.unresolved']*24
    for q in range(min(cut,5)+1):
        for w in range(2):
            for r in range(2):
                i = 12*w+6*r+q
                instr = f'{w}{"R" if r else "L"}{chr(65+q)}'
                child = table[:3*slot]+instr+table[3*slot+3:]
                kids[i] = read(lines,(child,max(cut,q+1)),roster,used)
    return n,st,kids,cut

def render(t):
    if isinstance(t,str):return t
    n,s,kids,_=t
    return f'.split {n} {s} (byCutMove [\n'+',\n'.join(map(render,kids))+'\n])'

def main():
    d1 = sys.argv[1]
    tsv, witness, out = map(Path,sys.argv[2:])
    PREFIX = f'Raw17_0RC_1LA_0RD_{d1}'
    NS = f'BB6.Agent35{PREFIX}'
    ROOT = f'1RB0RD1RC0RC1LB1LA---{d1}------------'
    assert d1 in ('0LD','0RD','1LD','1RD')
    farNS = 'BB6.Agent35Raw17FAR' if d1=='0RD' else f'BB6.Agent35Raw17FAR{d1}'
    out.mkdir(parents=True,exist_ok=True)
    roster={}
    for line in witness.read_text().splitlines():
        i,table,*_=line.split()
        assert table not in roster
        roster[table]=f'f{int(i):02}'
    lines=iter(tsv.read_text().splitlines());used=Counter()
    root=read(lines,(ROOT,4),roster,used)
    assert next(lines,None) is None
    assert used==Counter({k:1 for k in roster}), used
    n,s,kids,cut=root
    assert (n,s,cut)==(12,'(3,false)',4)
    header=f'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {NS}\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut {farNS}\n'
    valid=[]
    for q in range(5):
        for w in range(2):
            for r in range(2):
                i=12*w+6*r+q;valid.append(i);c=max(4,q+1);mv=f'⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩'
                data=f'import {PREFIX}Base\n'+header+f'def kid{i:02} : Cut := {render(kids[i])}\n'
                data+=f'theorem checked{i:02} : check 1000 (child {mv}) {c} kid{i:02} = true := by decide\n'
                data+=f'theorem count{i:02} : (residuals (child {mv}) {c} kid{i:02}).length = 0 := by decide\n'
                data+=f'#print axioms checked{i:02}\n#print axioms count{i:02}\nend {NS}\n'
                (out/f'{PREFIX}Kid{i:02}.lean').write_text(data)
    source=''.join(f'import {PREFIX}Kid{i:02}\n' for i in valid)+header
    source+='def kids : Move → Cut := byCutMove ['+','.join(f'kid{i:02}' if i in valid else '.unresolved' for i in range(24))+']\n'
    source+='''theorem kids_checked (mv : Move) (hv : mv.next.val ≤ 4) :
    check 1000 (child mv) (nextCut 4 mv) (kids mv) = true := by
  rcases mv with ⟨w,r,q⟩
  change q.val ≤ 4 at hv
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
'''
    for q in range(5):
        for i in (q,q+6,q+12,q+18):source+=f'  · exact checked{i:02}\n'
    source+='''def parentCut : Cut := .split 12 (3,false) kids

theorem parent_checked : check 1000 parent 4 parentCut = true := by
  change (BB6.Agent10ZipAudit.zipQueryOK 1000 parent 12 (3,false) &&
    BB6.Agent31ThreeHole.allMoves (fun mv =>
      if mv.next.val ≤ 4 then check 1000 (child mv) (nextCut 4 mv) (kids mv) else true)) = true
  simp only [Bool.and_eq_true]
  refine ⟨parent_query, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  by_cases h : mv.next.val ≤ 4
  · simp [h, kids_checked mv h]
  · simp [h]

def frontier := residuals parent 4 parentCut

theorem frontier_count : frontier.length = 0 := by decide

theorem frontier_nil : frontier = [] := List.length_eq_zero_iff.mp frontier_count

theorem frontier_mass : openMass 5 4 parentCut = 0 := by decide

theorem parent_bound (m : Machine) (hm : compatible parent m) : WeightedBound 1000 m := by
  apply BB6.Agent46CanonicalCut.bound_of_residuals 1000 1000 parent 4 parentCut
    (by omega) (by omega) parent_support parent_root parent_nohalt parent_checked _ m
    (BB6.Agent1Raw17.compatible_quotient_of_compatible parent m hm)
  intro e he
  change e ∈ frontier at he
  simp [frontier_nil] at he

theorem parent_cover : Cover (WeightedBound 1000) parent := Cover.leaf parent parent_bound

#print axioms parent_checked
#print axioms frontier_nil
#print axioms frontier_mass
#print axioms parent_cover
'''
    source+=f'end {NS}\n'
    (out/f'{PREFIX}.lean').write_text(source)
    print(f'{len(valid)} child modules; all {len(used)} bounded witnesses used exactly once')

if __name__=='__main__':main()
