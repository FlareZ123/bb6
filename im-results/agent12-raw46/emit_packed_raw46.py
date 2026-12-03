#!/usr/bin/env python3
"""Emit exact source proofs using the repository's existing MixedListCut.
Discovery data are untrusted: every leaf and every canonical child is checked.
"""
from collections import defaultdict
from dataclasses import dataclass,field
from pathlib import Path
import argparse,json

BOUND=120000
HARD={
 '1RB1LE1RC0RB0RD0RE1LD0LC1LF1LA0LA---':('Raw46Hard0RE','counter','safeCounter'),
 '1RB---1RC0RE0RD1RA1LD0LC0RB1RF1LF0LD':('Raw46Hard1RA','p0','safe0'),
 '1RB---1RC0RF0RD1RA1LD0LC1LE0LD0RB1RE':('Raw46Hard1RA','p1','safe1'),
 '1RB---1RC0RE0RD1RA1LD0LC0RF0LD0RB0LD':('Raw46Hard1RA','p2','safe2'),
 '1RB---1RC0RF0RD1RA1LD0LC0RB0LD0RE0LD':('Raw46Hard1RA','p3','safe3'),
 '1RB---1RC0RE0RD1RA1LD0LC0RF1LE0RB0LD':('Raw46Hard1RA','p4','safe4'),
 '1RB---1RC0RF0RD1RA1LD0LC0RB0LD0RE1LF':('Raw46Hard1RA','p5','safe5'),
 '1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB0LD':('Raw46Hard1RA','p6','safe6'),
 '1RB---1RC0RF0RD1RA1LD0LC0RB0LD1RE0LD':('Raw46Hard1RA','p7','safe7'),
 '1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB1LB':('Raw46Hard1RA','p8','safe8'),
 '1RB---1RC0RF0RD1RA1LD0LC0RB1LB1RE0LD':('Raw46Hard1RA','p9','safe9'),
 '1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB1LF':('Raw46Hard1RA','p10','safe10'),
 '1RB---1RC0RF0RD1RA1LD0LC0RB1LE1RE0LD':('Raw46Hard1RA','p11','safe11'),
 '1RB1RF1RC---0RD1LE1LD0LC0RA1LE1RA1RD':('Raw46HardLE','ternary','safeTernary'),
 '1RB0LF1RC1RE0RD1LE1LD0LC1LA0RB0RE---':('Raw46HardLE','late0','safe0'),
 '1RB1LF1RC1RE0RD1LE1LD0LC1LA0RB1RB---':('Raw46HardLE','late1','safe1'),
 '1RB---1RC1RE0RD1LE1LD0LC1LF0RB1RB1LA':('Raw46HardLE','late2','safe2'),
 '1RB---1RC1RE0RD1LE1LD0LC1LF0RB0RF1LA':('Raw46HardLE','late3','safe3'),
 '1RB0RE1RC0RF0RD1LE1LD0LC1RA0LE0LD---':('Raw46HardLE','shortLate','shortLateSafe'),
 '1RB0LF1RC---0RD1LE1LD0LC1RF1RA0LA0RE':('Raw46HardLE','longCycle','longCycleSafe'),
 '1RB1RD1RC1RA0RD1RE1LD0LC0LF---0RB1LF':('Raw46HardRE','ternary','safeTernary'),
}
def code(t):return 24 if t=='---' else 4*(ord(t[2])-65)+2*int(t[0])+int(t[1]=='R')
def codes(t):return '['+','.join(str(code(t[i:i+3])) for i in range(0,36,3))+']'
def move(a):return str(a//12)+('R' if a%12>=6 else 'L')+chr(65+a%6)
def bs(b):return 'true' if b else 'false'
def mvterm(a):return f'⟨{bs(a//12)},{bs(a%12>=6)},{a%6}⟩'
def slot(s):return f'({s//2},{bs(s%2)})'
def arr(xs):return '#['+','.join(xs)+']'
def trie(xs):
    if not xs:return '.empty'
    if xs=={0}:return '.leaf'
    return '(.branch '+trie({x//2 for x in xs if x%2==0})+' '+trie({x//2 for x in xs if x%2==1})+')'
def read_cert(path):
    for line in Path(path).read_text().splitlines():
        a=line.split();t=a[0];n=int(a[1]);j=2;graphs=[];dims=[]
        for _ in range(2):
            dim=int(a[j]);j+=1;dims.append(dim);d=[];es=[]
            for v in a[j:j+dim]:
                ds,ins=v.split(':');d.extend(map(int,ds.split(',')))
                es.append(sorted(tuple(map(int,e.split(','))) for e in ins.rstrip(';').split(';') if e))
            j+=dim
            assert len(d)==2*dim and all(0<=y<dim for y in d)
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
    data:tuple
    kids:list=field(default_factory=list)
    cost:int=1

def load_tree(path,root,cut,certs):
    todo=iter(Path(path).read_text().splitlines());seen=set();hard=set();count=0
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
                        a=12*w+6*r+q;c=read(t[:3*s]+move(a)+t[3*s+3:],max(cut,q+1));node.kids.append((a,c));node.cost+=c.cost
        elif ty==5:
            assert t in HARD;hard.add(t)
        else:assert ty in (1,2,3)
        return node
    result=read(root,cut);assert next(todo,None) is None and seen==set(certs)
    print('tree nodes',count,'candidate leaves',len(seen),'hard',len(hard),'cost',result.cost,flush=True);return result

def generate(tree,certs,out,prefix,ns,base,branch,budget):
    out.mkdir(parents=True,exist_ok=True);names=[];costs=[];depsmap={}
    def emit_node(node,external,imports):
        if id(node) in external:
            name=external[id(node)];return f'.bounded {codes(node.table)} {BOUND} {name}.safe'
        n,s,e,k,d,b=node.data
        if node.typ==0:return certs[node.table][0]
        if node.typ==1:return f'.closed (.last {n} {slot(s)})'
        if node.typ==2:return f'.closed (.cycle {e} {k} {bs(d)} ({b}))'
        if node.typ==3:return f'.state {n}'
        if node.typ==5:
            mod,src,safe=HARD[node.table];imports.add(mod)
            return f'.bounded {codes(node.table)} {BOUND} (fun m hm => BB6Generated.{mod}.{safe} m (by have h : FAR.fromCodes {codes(node.table)} = BB6Generated.{mod}.{src} := tableOK_sound _ _ (by decide); rw [h] at hm; exact hm))'
        return f'.split {n} {slot(s)} [\n'+',\n'.join(f'({mvterm(a)},{emit_node(c,external,imports)})' for a,c in node.kids)+']'
    def part(node):
        external={};cost=node.cost
        if node.typ==4:
            for a,c in sorted(node.kids,key=lambda x:x[1].cost,reverse=True):
                if cost<=budget:break
                if c.cost<=1:break
                external[id(c)]=part(c);cost-=c.cost-1
        name=prefix+f'P{len(names):05d}';deps=list(external.values());imports=set();body=emit_node(node,external,imports);cs=codes(node.table)
        head='import MixedListCut\n'+''.join(f'import {d}\n' for d in deps+sorted(imports))
        text=head+f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}.{name}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent1MixedListCut BB6.Agent3PackedCycle
open BB6.Agent31ThreeHole BB6.Agent1NGram BB6.Agent32FastBiDFA

def codes : List Nat := {cs}
def tree : BB6.Agent1MixedListCut.Tree := {body}
theorem checked : BB6.Agent1MixedListCut.checkAt {BOUND} 6 codes {node.cut} 0 startH tree = true := by decide
theorem safe (m : Machine) (hm : compatible (FAR.fromCodes codes) m) : WeightedBound {BOUND} m :=
  BB6.Agent1MixedListCut.cover {BOUND} 6 codes {node.cut} 0 startH tree (by decide) (by decide) (by decide) (by decide) (by rfl) checked m hm
end {ns}.{name}
'''
        (out/(name+'.lean')).write_text(text);names.append(name);costs.append(cost);depsmap[name]=deps
        return name
    root=part(tree);print('modules',len(names),'max cost',max(costs),'root',root,flush=True)
    (out/'plan.json').write_text(json.dumps(dict(root=root,modules=depsmap,costs=dict(zip(names,costs))),indent=2)+'\n')
    target=f'BB6.Agent1{base}.parent' if branch=='all' else f'BB6.Agent1{base}.child {mvterm(int(branch))}'
    (out/(prefix+'Root.lean')).write_text(f'''import {root}
import {base}Base
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole

def parent : PartialMachine := {target}
theorem parent_eq : parent = FAR.fromCodes {root}.codes := tableOK_sound _ _ (by decide)
theorem safe (m : Machine) (hm : compatible parent m) : WeightedBound {BOUND} m := by
  rw [parent_eq] at hm
  exact {root}.safe m hm
theorem cover : Cover (WeightedBound {BOUND}) parent := .leaf parent safe
#print axioms cover
end {ns}
''')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('mv',choices=['1LE','1RE','0RE','1RA','0LE','1LA']);ap.add_argument('branch');ap.add_argument('--budget',type=int,default=1500);a=ap.parse_args();stem=f'packed-{a.mv}-{a.branch}';root=f'1RB---1RC---0RD{a.mv}1LD0LC------------';cut=4 if a.mv in ('1RA','1LA') else 5
    if a.branch!='all':
        idx=int(a.branch);slot=3 if a.mv in ('1RA','1LA') else 8;root=root[:3*slot]+move(idx)+root[3*slot+3:];cut=max(cut,idx%6+1)
    certs=dict(read_cert(stem+'.cert'));tree=load_tree(stem+'.tsv',root,cut,certs);prefix='R46'+a.mv+'K'+a.branch;ns='BB6.Agent12Packed.'+prefix;base='Raw46_'+a.mv.title();generate(tree,certs,Path(stem),prefix,ns,base,a.branch,a.budget)
if __name__=='__main__':main()
