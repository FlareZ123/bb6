#!/usr/bin/env python3
"""Join the compact shards and sparse FAR bank to the original root cover."""
import argparse
import json
from pathlib import Path

NS = 'BB6.Agent40Raw34SparseEndgame'


def emit_index(output, names):
    def emit(name, children, child_rows):
        prefix = NS + '.' + name
        body = [*(f'import {child}' for child in children),
                'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
                f'namespace {prefix}', f'open BB6Coverage BB6.Agent50Raw34Plan {NS}',
                'def groups : List (List (List Nat)) := [',
                ',\n'.join('  '+NS+'.'+child+'.'+child_rows for child in children), ']',
                'def allRows : List (List Nat) := groups.flatten',
                'theorem cover_mem (row : List Nat) (h : row ∈ allRows) :',
                '    Cover (Good sparseRows) (table row) := by',
                '  obtain ⟨s,hs,hr⟩ := List.mem_flatten.mp h',
                '  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hs',
                '  rcases hs with ' + ' | '.join('rfl' for _ in children)]
        body += [f'  · exact {NS}.{child}.cover_mem row hr' for child in children]
        body += ['#print axioms cover_mem', f'end {prefix}', '']
        (output/(name+'.lean')).write_text('\n'.join(body))
    groups=[]
    for i in range(0,len(names),15):
        name=f'Raw34SparseEndgameGroup{i//15:02d}'
        emit(name,names[i:i+15],'rows')
        groups.append(name)
    emit('Raw34SparseEndgameIndex',groups,'allRows')
    (output/'Raw34SparseEndgameCover.lean').write_text(f'''import Raw34PairD1LF_F0LDDepth6Sharded
import Raw34SparseEndgameIndex
import Raw34CylinderBank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent50Raw34Plan

theorem root_rows_eq : Raw34SparseEndgameIndex.allRows =
    BB6.Agent40Raw34PairD1LF_F0LDDepth6Data.residualRows := by decide +kernel

theorem sparse_rows_eq : sparseRows = BB6.Agent50Raw34Cylinder.allRows := by decide +kernel

theorem cover : Cover (DecidedBelow 128) BB6.Agent40Raw34PairD1LF_F0LDDepth6Data.parent := by
  apply Cover.leaf
  intro m hm
  rcases BB6.Agent40Raw34PairD1LF_F0LDDepth6Sharded.cover.sound m hm with hd | hr
  · exact hd
  · rcases hr with ⟨j,row,hj,hrow⟩
    have hmem : row ∈ Raw34SparseEndgameIndex.allRows := by
      rw [root_rows_eq]
      rcases List.getElem?_eq_some_iff.mp hj with ⟨hidx,hget⟩
      exact List.mem_of_getElem hget
    rcases (Raw34SparseEndgameIndex.cover_mem row hmem).sound m hrow with hd | hs
    · exact hd
    · rcases hs with ⟨k,s,hk,hs⟩
      have hmem' : s ∈ BB6.Agent50Raw34Cylinder.allRows := by
        rw [← sparse_rows_eq]
        rcases List.getElem?_eq_some_iff.mp hk with ⟨hidx,hget⟩
        exact List.mem_of_getElem hget
      exact (BB6.Agent50Raw34Cylinder.cover_mem s hmem').sound m hs
#print axioms root_rows_eq
#print axioms sparse_rows_eq
#print axioms cover
end {NS}
''')

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    emit_index(a.output, json.loads((a.output/'manifest.json').read_text())['names'])
