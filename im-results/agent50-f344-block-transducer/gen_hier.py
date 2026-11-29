#!/usr/bin/env python3
"""Generate source proofs from the hierarchical block replay's untrusted DAG.
Every child reference and exact entry, exit and cost is kernel-checked.
"""
import argparse
from pathlib import Path
from collections import defaultdict

ap=argparse.ArgumentParser()
ap.add_argument('dag',type=Path)
ap.add_argument('out',type=Path)
ap.add_argument('--tag',default='Pump')
ap.add_argument('--chunk',type=int,default=128)
ap.add_argument('--group',type=int,default=4)
ap.add_argument('--max-width',type=int,default=2048)
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
levels=defaultdict(list)
ids={}
for i,line in enumerate(a.dag.read_text().splitlines()):
    n,q,h,w,Q,H,W,k,c,*refs=line.split()
    n,q,h,Q,H,k,c=map(int,(n,q,h,Q,H,k,c))
    assert len(w)==len(W)==n and len(refs)==c
    refs=[ids[int(r)] for r in refs]
    ids[i]=len(levels[n])
    levels[n].append((f'⟨⟨{q},{h+1},{int(w[::-1],2)}⟩,⟨{Q},{H+1},{int(W[::-1],2)}⟩,{k}⟩',refs))
ns=f'BB6.Agent50HierBlock.{a.tag}'
base=f'Hier{a.tag}'
header=lambda imports:'\n'.join('import '+i for i in imports)+f'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller\n'

def leaf_tree(xs):
    if not xs: return 'Bank.empty'
    if len(xs)==1:
        s,r=xs[0]
        return f'(Bank.leaf {s} [{",".join(map(str,r))}])'
    return f'(Bank.fork {leaf_tree(xs[::2])} {leaf_tree(xs[1::2])})'

for n,xs in sorted(levels.items()):
    if n>a.max_width:break
    prefix=f'{base}W{n}'
    prev=f'{base}W{n//2}'
    dep=['HierBlock','TernaryController'] if n==1 else [prev]
    chunks=[]
    def split(xs):
        if len(xs)<=a.chunk:
            i=len(chunks);chunks.append(leaf_tree(xs))
            return i
        return split(xs[::2]),split(xs[1::2])
    tree=split(xs)
    def bterm(t):return f'chunk{n}_{t}' if isinstance(t,int) else f'(Bank.fork {bterm(t[0])} {bterm(t[1])})'
    def gterm(t):return f'good{n}_{t}' if isinstance(t,int) else f'(fork_good {gterm(t[0])} {gterm(t[1])})'
    modules=[]
    for j in range(0,len(chunks),a.group):
        lines=[header(dep)]
        for i in range(j,min(j+a.group,len(chunks))):
            name=f'chunk{n}_{i}';good=f'good{n}_{i}'
            lines.append(f'def {name} : Bank := {chunks[i]}')
            checker=f'base_sound table {name}' if n==1 else f'level_sound bankGood{n//2} {name}'
            lines.append(f'theorem {good} : BankGood table {n} {name} := {checker} (by decide)')
        module=f'{prefix}Part{j//a.group:04d}'
        (a.out/(module+'.lean')).write_text('\n'.join(lines)+f'\nend {ns}\n')
        modules.append(module)
    lines=[header(modules),f'def bank{n} : Bank := {bterm(tree)}',f'theorem bankGood{n} : BankGood table {n} bank{n} := {gterm(tree)}',f'#print axioms bankGood{n}',f'end {ns}']
    (a.out/(prefix+'.lean')).write_text('\n'.join(lines)+'\n')
    print(f'width {n}: {len(xs)} nodes, {len(chunks)} chunks, {len(modules)} modules')
