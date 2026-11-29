#!/usr/bin/env python3
"""Emit sharded packed mixed-cut proofs from exact preorder and untrusted DFA data."""
from pathlib import Path
from collections import defaultdict
from dataclasses import dataclass, field
import json,sys

BOUND=1000
ROOT='1RB0RD1RC---0LC0LA------------------'
PREFIX='R19LaRd'
NS='BB6.Agent1Raw19LaRd'

def code(t):
    if t=='---':return 24
    return 4*(ord(t[2])-65)+2*int(t[0])+int(t[1]=='R')
def codes(t):return '['+','.join(str(code(t[i:i+3])) for i in range(0,36,3))+']'
def move(a):return str(a//12)+('R' if a%12>=6 else 'L')+chr(65+a%6)
def bs(b):return 'true' if b else 'false'
def slot(s):return f'({s//2},{bs(s%2)})'
def arr(xs):return '#['+','.join(xs)+']'
def trie(xs):
    if not xs:return '.empty'
    if xs=={0}:return '.leaf'
    return '(.branch '+trie({x//2 for x in xs if x%2==0})+' '+trie({x//2 for x in xs if x%2==1})+')'

def read_cert(path,params):
    for line in Path(path).read_text().splitlines():
        a=line.split();t=a[0];n=int(a[params]);j=params+1;graphs=[];dims=[]
        for _ in range(2):
            dim=int(a[j]);j+=1;dims.append(dim);d=[];es=[]
            for v in a[j:j+dim]:
                ds,ins=v.split(':');d.extend(map(int,ds.split(',')))
                es.append(sorted(tuple(map(int,e.split(','))) for e in ins.rstrip(';').split(';') if e))
            j+=dim
            assert len(d)==2*dim
            assert all(0<=y<dim for y in d)
            assert all(b in (0,1) and 0<=x<dim for e in es for b,x in e)
            graphs.append('⟨'+arr(map(str,d))+','+arr('['+','.join(f'({bs(b)},{x})' for b,x in e)+']' for e in es)+'⟩')
        S={tuple(map(int,x.split(','))) for x in a[j].rstrip(';').split(';') if x};assert len(S)==n and j+1==len(a)
        rows=defaultdict(set)
        for s,l,r in S:
            assert 0<=s<12 and 0<=l<dims[0] and 0<=r<dims[1]
            rows[s,l].add(r)
        rs=[]
        for s in range(12):
            last=max((l for ss,l in rows if ss==s),default=-1)
            rs.append(arr(trie(rows[s,l]) for l in range(last+1)))
        yield t,('.automata ⟨'+','.join(graphs)+','+arr(rs)+'⟩',n)

@dataclass(slots=True)
class Node:
    table:str
    cut:int
    typ:int
    data:tuple[int,...]
    kids:list=field(default_factory=list)
    cost:int=1

def load_tree(path,certs):
    todo=iter(Path(path).read_text().splitlines());seen=set();count=0
    def read(table,cut):
        nonlocal count
        t,k,ty,*data=next(todo).split();k,ty=int(k),int(ty);d=tuple(map(int,data));assert t==table and k==cut and len(d)==6
        count+=1;node=Node(t,k,ty,d)
        if ty==0:
            assert t in certs and t not in seen
            seen.add(t);node.cost+=certs[t][1]//3
        elif ty==4:
            n,s,*_=d;assert t[3*s:3*s+3]=='---'
            for q in range(min(cut,5)+1):
                for w in range(2):
                    for r in range(2):
                        a=12*w+6*r+q;ct=t[:3*s]+move(a)+t[3*s+3:];c=read(ct,max(cut,q+1));node.kids.append((a,c));node.cost+=c.cost
        else:assert ty in (1,2,3)
        return node
    root=read(ROOT,4);assert next(todo,None) is None and seen==set(certs)
    print('tree nodes',count,'candidate leaves',len(seen),'cost',root.cost,flush=True)
    return root

def generate(tree,certs,out,budget):
    out.mkdir(parents=True,exist_ok=True);names=[];costs=[];depsmap={}
    def emit_node(node,external):
        if id(node) in external:
            name=external[id(node)]
            return f'.bounded {codes(node.table)} {BOUND} {name}.safe'
        n,s,e,k,d,b=node.data
        if node.typ==0:return certs[node.table][0]
        if node.typ==1:return f'.closed (.last {n} {slot(s)})'
        if node.typ==2:return f'.closed (.cycle {e} {k} {bs(d)} ({b}))'
        if node.typ==3:return f'.state {n}'
        return f'.split {n} {slot(s)} [\n'+',\n'.join(f'(⟨{bs(a//12)},{bs(a%12>=6)},{a%6}⟩,{emit_node(c,external)})' for a,c in node.kids)+']'
    def part(node):
        external={};cost=node.cost
        if node.typ==4:
            for a,c in sorted(node.kids,key=lambda x:x[1].cost,reverse=True):
                if cost<=budget:break
                if c.cost<=1:break
                external[id(c)]=part(c);cost-=c.cost-1
        name=PREFIX+f'P{len(names):05d}'
        deps=list(external.values());body=emit_node(node,external);cs=codes(node.table)
        head='import MixedListCut\n'+''.join(f'import {d}\n' for d in deps)
        text=head+f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}.{name}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent1MixedListCut BB6.Agent3PackedCycle
open BB6.Agent31ThreeHole BB6.Agent1NGram BB6.Agent32FastBiDFA

def codes : List Nat := {cs}
def tree : BB6.Agent1MixedListCut.Tree := {body}
theorem checked : BB6.Agent1MixedListCut.checkAt {BOUND} 7 codes {node.cut} 0 startH tree = true := by decide
theorem safe (m : Machine) (hm : compatible (FAR.fromCodes codes) m) : WeightedBound {BOUND} m :=
  BB6.Agent1MixedListCut.cover {BOUND} 7 codes {node.cut} 0 startH tree (by decide) (by decide) (by decide) (by decide) (by rfl) checked m hm
end {NS}.{name}
'''
        (out/(name+'.lean')).write_text(text);names.append(name);costs.append(cost);depsmap[name]=deps
        return name
    root=part(tree);print('modules',len(names),'max cost',max(costs),'root',root,flush=True)
    (out/'plan.json').write_text(json.dumps(dict(root=root,modules=depsmap,costs=dict(zip(names,costs))),indent=2)+'\n')
    (out/(PREFIX+'Root.lean')).write_text(f'''import {root}
import Raw19_0LaBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole

def parent : PartialMachine := BB6.Agent1Raw19_0La.child ⟨false,true,3⟩
theorem parent_eq : parent = FAR.fromCodes {root}.codes :=
  tableOK_sound _ _ (by decide)
theorem cover (m : Machine) (hm : compatible parent m) : WeightedBound {BOUND} m := by
  rw [parent_eq] at hm
  exact {root}.safe m hm
#print axioms cover
end {NS}
''')
    return root

def hard_proofs(out):
    """Standalone five hard leaf certificates, independent of the cut."""
    out=Path(out)
    header='import MixedListCut\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent1MixedListCut BB6.Agent3PackedCycle BB6.Agent31ThreeHole BB6.Agent1NGram BB6.Agent32FastBiDFA\n'
    hard={}
    for line in Path('recipes.tsv').read_text().splitlines():
        t,l,r=line.split()
        if l.startswith(('C','W')):hard[t]=l
    assert len(hard)==5
    with out.open('w') as f:
        f.write(header)
        i=0
        for t,(c,n) in read_cert('hard.cert',2):
            if t not in hard:continue
            f.write(f'\nnamespace Hard{i}\ndef codes : List Nat := {codes(t)}\ndef cert : BB6.Agent32FastBiDFA.Cert := {c.removeprefix(".automata ")}\ntheorem checked : BB6.Agent32FastBiDFA.check (FAR.fromCodes codes) cert = true := by decide\ntheorem never (m : Machine) (hm : compatible (FAR.fromCodes codes) m) : NeverHalts m := BB6.Agent32FastBiDFA.never _ cert checked m hm\n#print axioms never\nend Hard{i}\n')
            i+=1
        assert i==5

def main():
    out=Path(sys.argv[1]);budget=int(sys.argv[2]) if len(sys.argv)>2 else 1500
    certs={}
    for path,n in [('0RD.cert',9),('0RD.morecert',9),('hard.cert',2)]:
        for t,c in read_cert(path,n):assert t not in certs;certs[t]=c
    assert len(certs)==10842
    root=load_tree('tree.tsv',certs);generate(root,certs,out,budget)
    hard_proofs(out/'HardLeaves.lean')
if __name__=='__main__':main()
