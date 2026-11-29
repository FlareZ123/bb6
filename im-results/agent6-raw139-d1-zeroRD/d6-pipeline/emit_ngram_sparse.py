#!/usr/bin/env python3
"""Emit a sparse-edge n-gram proof from one strong_emit JSONL record.
No enumeration of the 2^k possible windows, and no 2^(2^k)-scale mask.
All membership and transition closure are checked by Lean's kernel.
"""
import argparse,json
from pathlib import Path

def tree(xs):
    xs=sorted(set(xs))
    def emit(lo,hi):
        if hi==lo:return '.empty'
        if hi==lo+1:return f'(.one {xs[lo]})'
        mid=(lo+hi)//2
        return f'(.split {xs[mid]} {emit(lo,mid)} {emit(mid,hi)})'
    return emit(0,len(xs))

def emit(c):
    assert c['type']=='ng'
    k=c['k'];M=1<<k;rows=[[] for _ in range(12)]
    for x in c['states']:
        assert 0<=x<12*M*M
        rows[x//(M*M)].append(x%(M*M))
    # strong_emit's bit mask v records both possible successor bits.
    edges=[tree(2*x+b for x,v in e for b in range(2) if v>>b&1) for e in c['edges']]
    ns='BB6.Agent6NGramSparse';name=f'H{c["id"]}'
    return '\n'.join([f'namespace {name}',f'def ctr : PartialMachine := FAR.fromCodes {c["p"]}',
      f'def cert : {ns}.Cert := ⟨{k-1},{edges[0]},{edges[1]},#[{",".join(map(tree,rows))}]⟩',
      f'theorem checked : {ns}.Valid ctr cert := by',
      '  refine ⟨by decide +kernel, ?_⟩',
      '  intro q a',
      '  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega',
      '  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases a <;> decide +kernel',
      f'theorem never (m : Machine) (hm : compatible ctr m) : NeverHalts m := {ns}.never ctr cert checked m hm',
      '#print axioms never',f'end {name}'])+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('jsonl',type=Path);p.add_argument('output',type=Path);p.add_argument('--id',type=int,required=True);p.add_argument('--namespace',default='SparseProof')
    a=p.parse_args();matches=[c for c in map(json.loads,a.jsonl.open()) if c['id']==a.id];assert len(matches)==1
    a.output.write_text('import NGramSparseEdges\nimport NormalizedPrefixAudit\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent6NormalizedPrefix\nnamespace '+a.namespace+'\n'+emit(matches[0])+'end '+a.namespace+'\n')
