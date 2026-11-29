#!/usr/bin/env python3
"""Emit independently checked F1=1LE cuts, sharding at bounded subtree edges."""
import sys,pathlib,json
from collections import defaultdict
out=pathlib.Path(sys.argv[1]); data=pathlib.Path(sys.argv[2]);tools=pathlib.Path(sys.argv[3]);sys.path.insert(0,str(tools))
import emit_packed132 as ep
import run42
out.mkdir(exist_ok=True,parents=True)
ns='BB6.Agent50F344F1';header=f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot
'''
order=[]; certmodule={}; subtrees={}; levels=defaultdict(list)
def write(name,body,imports,level=0):
 (out/(name+'.lean')).write_text('import F1OneLEBase\nimport F1OneLE414\n'+''.join(f'import {m}\n' for m in sorted(set(imports)))+header+body+f'\nend {ns}\n');order.append(name);levels[level].append(name)
ids={t:int(i) for i,t in (l.split() for l in (data/'unknown.tsv').read_text().splitlines())};tabs={i:t for t,i in ids.items()}
certs={}
for kind,file in [('ngram','ngram.tsv'),('run','run.tsv')]:
 for line in (data/file).read_text().splitlines():
  i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
assert set(certs)|{414,432}==set(range(len(ids))) and len(ids)==827
# Shard by 15 certificates, with a byte cap to avoid very large elaborations.
chunk=[];nbytes=0;group=0
def flush():
 global chunk,nbytes,group
 if not chunk:return
 name=f'F1OneLECert{group:03}';group+=1
 write(name,''.join(src+f'\n#print axioms M{i}.safe\n' for i,src in chunk),[],0)
 for i,_ in chunk:certmodule[i]=name
 chunk=[];nbytes=0
for i,(kind,p) in sorted(certs.items()):
 src=(ep.cert_ng if kind=='ngram' else ep.cert_run)(i,tabs[i],p)
 if len(chunk)>=15 or nbytes+len(src)>90000:flush()
 chunk.append((i,src));nbytes+=len(src)
flush()
count=0
bound=7014
# The discovery's typ=2 e,k,dir,b are entry, period, direction, boundary.
def render(n,imports,threshold):
 if n.typ==0:
  i=ids[n.table]
  if i in (414,432):return f'.bounded OneLE{i}.table 0 (fun m hm => weighted_never 0 m (OneLE{i}.never m hm))',0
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
 if name is None:count+=1;name=f'F1OneLETree{count:04}'
 imports=set();cut,maxlevel=render(n,imports,threshold);cs=ep.codes(n.table)
 body=f'''namespace {name}
def codes : List Nat := {cs}
def table : PartialMachine := FAR.fromCodes codes
def cut : Cut := {cut}
theorem checked : check 7014 table 6 cut = true := by decide
theorem no_residuals : residuals table 6 cut = [] := by decide
theorem closed : ∀ m, compatible table m → WeightedBound 7014 m := by
  exact close codes cut (by decide) checked no_residuals
#print axioms closed
end {name}
'''
 level=maxlevel+1;write(name,body,imports,level);return name,level
root=ep.parse(iter((data/'1LE.tsv').read_text().splitlines()),'1RB0RC0LA---1LD---1LE---1RF------1LE')
name,level=emit_tree(root,240,'F1OneLE')
(out/'F1OneLEorder.txt').write_text('\n'.join(order)+'\n');(out/'F1OneLElevels.json').write_text(json.dumps(levels));print('generated',len(certs),'hard certs,',len(order),'modules,',len(levels),'levels; root',root.size)
