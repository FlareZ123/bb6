#!/usr/bin/env python3
"""Emit independently checked F0 sibling cuts, sharding at bounded subtree edges."""
import sys,pathlib,json
from collections import defaultdict
out=pathlib.Path(sys.argv[1]); data=pathlib.Path(sys.argv[2]);tools=pathlib.Path(sys.argv[3]);sys.path.insert(0,str(tools))
import emit_packed132 as ep
import run42
import phase_dfa
out.mkdir(exist_ok=True,parents=True)
ns='BB6.Agent34F344F0';header=f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot
'''
order=[]; certmodule={}; subtrees={}; levels=defaultdict(list)
def write(name,body,imports,level=0):
 (out/(name+'.lean')).write_text('import F0CutBase\n'+''.join(f'import {m}\n' for m in sorted(set(imports)))+header+body+f'\nend {ns}\n');order.append(name);levels[level].append(name)
ids={t:int(i) for i,t in (l.split() for l in (data/'unknown.tsv').read_text().splitlines())};tabs={i:t for t,i in ids.items()}
certs={}
for kind,file in [('ngram','ngram.tsv'),('run','run.tsv'),('run','extended.tsv')]:
 for line in (data/file).read_text().splitlines():
  i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
for line in (data/'phase.tsv').read_text().splitlines():
 i,p=line.split(maxsplit=1);i=int(i);p=json.loads(p)
 if p is not None:assert i not in certs;certs[i]=('phase',p)
base4={212:True,450:False}
assert set(certs)|set(base4)==set(range(len(ids))) and len(ids)==1684
# Use the existing checked graph emitter, supplying exact custom DFA discovery.
def phase_cert(i,t,p):
 l,r,n=p; old=ep.discover
 ep.discover=lambda table,*args:run42.discover(table,l[0],tuple(l[1]),30000,right=(r[0],tuple(r[1])))
 try:return ep.cert_run(i,t,['phase',str(n)])
 finally:ep.discover=old
# Shard by 15 certificates, with a byte cap to avoid very large elaborations.
chunk=[];nbytes=0;group=0
def flush():
 global chunk,nbytes,group
 if not chunk:return
 name=f'F0Cert{group:03}';group+=1
 write(name,''.join(src+f'\n#print axioms M{i}.safe\n' for i,src in chunk),[],0)
 for i,_ in chunk:certmodule[i]=name
 chunk=[];nbytes=0
for i,(kind,p) in sorted(certs.items()):
 src=(ep.cert_ng if kind=='ngram' else ep.cert_run if kind=='run' else phase_cert)(i,tabs[i],p)
 if len(chunk)>=15 or nbytes+len(src)>90000:flush()
 chunk.append((i,src));nbytes+=len(src)
flush()
count=0
bound=7014
# The discovery's typ=2 e,k,dir,b are entry, period, direction, boundary.
def render(n,imports,threshold):
 if n.typ==0:
  i=ids[n.table]
  if i in base4:
   v=str(base4[i]).lower();return f'.bounded (Base4.table {v}) 0 (fun m hm => weighted_never 0 m (Base4.never {v} m hm))',0
  imports.add(certmodule[i]);return f'.bounded M{i}.table 0 M{i}.safe',0
 if n.typ==1:return f'.closed (.last {n.n} {ep.slot(n.slot)})',0
 if n.typ==2:return f'.closed (.cycle {n.end} {n.period} {ep.b(n.direction)} ({n.blank}))',0
 if n.typ==3:return f'.state {n.n}',0
 assert n.typ==4
 terms=[];maxlevel=0
 for k in n.kids:
  if k.size>threshold:
   name,level=emit_tree(k,threshold);imports.add(name);terms.append(f'.bounded {name}.table 7014 {name}.closed');maxlevel=max(maxlevel,level)
  else:
   term,level=render(k,imports,threshold);terms.append(term);maxlevel=max(maxlevel,level)
 return f'.split {n.n} {ep.slot(n.slot)} (byCutMove [\n'+',\n'.join(terms)+'])',maxlevel

def emit_tree(n,threshold=240,name=None):
 global count
 if name is None:count+=1;name=f'F0Tree{count:04}'
 imports=set();cut,maxlevel=render(n,imports,threshold);cs=ep.codes(n.table)
 body=f'''namespace {name}
def codes : List Nat := {cs}
def table : PartialMachine := FAR.fromCodes codes
def cut : Cut := {cut}
theorem checked : check 7014 table 6 cut = true := by decide
theorem no_residuals : residuals table 6 cut = [] := by decide
theorem closed : ∀ m, compatible table m → WeightedBound 7014 m :=
  close codes cut (by decide) checked no_residuals
#print axioms closed
end {name}
'''
 level=maxlevel+1;write(name,body,imports,level);return name,level
roots={};input_rows=[l.split() for l in (data/'input.tsv').read_text().splitlines()]
for mv,t in input_rows:
 lines=iter((data/(mv+'.tsv')).read_text().splitlines());root=ep.parse(lines,t);assert next(lines,None) is None
 name='F0'+mv[2]+mv[1]+mv[0];roots[mv]=emit_tree(root,240,name)
 print(mv,root.size,roots[mv],flush=True)
# All ordinary F0 moves covered by fourteen directly checked side cycles and nine closed siblings.
base='1RB0RC0LA---1LD---1LE---1RF------0RF';side={}
for mv,t in (l.split() for l in (data/'simple.tsv').read_text().splitlines()):
 lines=iter((data/('simple'+mv+'.tsv')).read_text().splitlines());n=ep.parse(lines,t);assert n.typ==2 and next(lines,None) is None;side[mv]=n
terms=[];imports=[]
for mv in [w+d+q for w in '01' for d in 'LR' for q in 'ABCDEF']:
 if mv=='1RA':terms.append('.bounded BB6.Agent34F344E1.Join.p6 7014 h')
 elif mv in side:terms.append(render(side[mv],set(),240)[0])
 else:
  name,_=roots[mv];imports.append(name);terms.append(f'.bounded {name}.table 7014 {name}.closed')
body=f'''namespace Join
def codes : List Nat := {ep.codes(base)}
def p5 : PartialMachine := FAR.fromCodes codes
abbrev P6Bound := ∀ m, compatible BB6.Agent34F344E1.Join.p6 m → WeightedBound 7014 m
def cut (h : P6Bound) : Cut := .split 8 (5,false) (byCutMove [
'''+',\n'.join(terms)+'''])
theorem checked (h : P6Bound) : check 7014 p5 6 (cut h) = true := rfl
theorem no_residuals (h : P6Bound) : residuals p5 6 (cut h) = [] := rfl
theorem p5_bound (h : P6Bound) : ∀ m, compatible p5 m → WeightedBound 7014 m :=
 close codes (cut h) (by decide) (checked h) (no_residuals h)
theorem p5_of_p7 (h : BB6.Agent34F344E1.Join.P7Bound) : ∀ m, compatible p5 m → WeightedBound 7014 m :=
 p5_bound (BB6.Agent34F344E1.Join.p6_bound h)
#print axioms p5_bound
#print axioms p5_of_p7
end Join
'''
write('F0Join',body,imports,max(l for _,l in roots.values())+1)
(out/'F0order.txt').write_text('\n'.join(order)+'\n');(out/'F0levels.json').write_text(json.dumps(levels));print('generated',len(certs),'hard certs,',len(order),'modules,',len(levels),'levels')
