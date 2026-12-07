#!/usr/bin/env python3
"""Sharded, independently checked cuts for disjoint Raw0 F1 siblings."""
import json,pathlib,sys
from collections import defaultdict
out,data,tools=(pathlib.Path(p).resolve() for p in sys.argv[1:4])
config=json.loads(pathlib.Path(sys.argv[4]).read_text())
move=config['move']; name=config['name']; prefix=config.get('prefix','F1'+name)
bound=config.get('bound',7014)
close_call='close' if bound==7014 else f'close_at {bound}'
ns=config.get('namespace','BB6.Agent50F344F1.'+name)
out.mkdir(parents=True,exist_ok=True);sys.path.insert(0,str(tools))
import emit_packed132 as ep
import run42
from minimize132 import minimize
header=f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot BB6.Agent50F344F1
'''
order=[]; certmodule={};levels=defaultdict(list)
direct={int(i):v for i,v in config.get('direct',{}).items()}
bounded_direct={int(i):v for i,v in config.get('bounded_direct',{}).items()}
asym={int(i):v for i,v in config.get('asym',{}).items()}
late={int(i):v for i,v in config.get('late',{}).items()}
def write(module,body,imports=(),level=0):
    imports=set(imports)|{'F1OneLEBase'}
    if not config.get('local_direct_imports'): imports |= {v[0] for v in direct.values()}
    if bound!=7014:imports.add('F1BoundBase')
    (out/(module+'.lean')).write_text(''.join(f'import {m}\n' for m in sorted(imports))+header+body+f'\nend {ns}\n')
    order.append(module);levels[level].append(module)
ids={t:int(i) for i,t in (line.split() for line in (data/'unknown.tsv').read_text().splitlines())};tabs={i:t for t,i in ids.items()}
certs={}
for kind,file in [('ngram','ngram.tsv'),('run','run.tsv')]:
    for line in (data/file).read_text().splitlines():
        i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
for i,v in asym.items():
    assert i not in certs;certs[i]=('asym',v)
assert set(certs).isdisjoint(direct) and set(certs).isdisjoint(late) and set(direct).isdisjoint(late)
assert set(bounded_direct).isdisjoint(set(certs)|set(direct)|set(late))
assert set(certs)|set(direct)|set(late)|set(bounded_direct)==set(range(len(ids))) and len(ids)==config['hard']
for i,v in direct.items():assert tabs[i]==v[2]
for i,v in bounded_direct.items():assert tabs[i]==v[2] and v[3]<=bound
for i,(n,q,a,t) in late.items():assert tabs[i]==t and t.count('---')==1 and t[3*(2*q+a):3*(2*q+a)+3]=='---' and n+1<=bound

def cert_asym(i,t,row):
    l,r,n=row
    # Existing emitter's graph serialization and minimization are used unchanged.
    orig=ep.discover
    def asymmetric(table,kind,params):
        assert table==t and kind==l[0] and tuple(params)==tuple(l[1])
        return run42.discover(table,kind,params,right=(r[0],tuple(r[1])))
    ep.discover=asymmetric
    try:src=ep.cert_run(i,t,[l[0],*l[1],n])
    finally:ep.discover=orig
    if n >= 3000:
        # Bound peak kernel reduction memory by checking individual rows.
        marker='theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide'
        rows='\n'.join(f'theorem row_checked{j} : BB6.Agent32FastBiDFA.rowCheck table cert {j//2} {str(bool(j%2)).lower()} = true := by decide' for j in range(12))
        proof='\n'.join([
            rows,
            'theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by',
            '  apply BB6.Agent32FastBiDFA.check_of_rows (by decide) (by decide) (by decide)',
            '  intro q a',
            '  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega',
            '  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a',
            *[f'  · exact row_checked{j}' for j in range(12)],
        ])+'\n'
        assert marker in src
        src=src.replace(marker,proof,1)
    return src

chunk=[]; nbytes=0; group=0
def flush():
    global chunk,nbytes,group
    if not chunk:return
    mod=f'{prefix}Cert{group:03}';group+=1
    write(mod,''.join(s+f'\n#print axioms M{i}.safe\n' for i,s in chunk))
    for i,_ in chunk:certmodule[i]=mod
    chunk=[];nbytes=0
for i,(kind,p) in sorted(certs.items()):
    s={'ngram':ep.cert_ng,'run':ep.cert_run,'asym':cert_asym}[kind](i,tabs[i],p)
    if len(chunk)>=15 or nbytes+len(s)>90000:flush()
    chunk.append((i,s));nbytes+=len(s)
flush()
count=0
def render(n,imports,threshold):
    if n.typ==0:
        i=ids[n.table]
        if i in late:
            steps,q,a,_=late[i]
            return f'.closed (.last {steps} ({q}, {str(bool(a)).lower()}))',0
        if i in bounded_direct:
            module,theorem,_,cap=bounded_direct[i];imports.add(module);table=theorem.rsplit('.',1)[0]+'.table'
            return f'.bounded {table} {cap} {theorem}',0
        if i in direct:
            module,theorem,_=direct[i];imports.add(module);table=theorem.rsplit('.',1)[0]+'.table'
            return f'.bounded {table} 0 (fun m hm => weighted_never 0 m ({theorem} m hm))',0
        imports.add(certmodule[i]);return f'.bounded M{i}.table 0 M{i}.safe',0
    if n.typ==1:return f'.closed (.last {n.n} {ep.slot(n.slot)})',0
    if n.typ==2:return f'.closed (.cycle {n.end} {n.period} {ep.b(n.direction)} ({n.blank}))',0
    if n.typ==3:return f'.state {n.n}',0
    assert n.typ==4
    terms=[];maxlevel=0
    for child in n.kids:
        if child.size>threshold:
            mod,level=emit_tree(child,threshold);imports.add(mod);terms.append(f'.bounded {mod}.table {bound} {mod}.closed')
        else:term,level=render(child,imports,threshold)
        if child.size<=threshold:terms.append(term)
        maxlevel=max(maxlevel,level)
    return f'.split {n.n} {ep.slot(n.slot)} (byCutMove [\n'+',\n'.join(terms)+'])',maxlevel

def emit_tree(n,threshold=240,module=None):
    global count
    if module is None:count+=1;module=f'{prefix}Tree{count:04}'
    imports=set();cut,maxlevel=render(n,imports,threshold);cs=ep.codes(n.table)
    body=f'''namespace {module}
def codes : List Nat := {cs}
def table : PartialMachine := FAR.fromCodes codes
def cut : Cut := {cut}
theorem checked : check {bound} table 6 cut = true := by decide
theorem no_residuals : residuals table 6 cut = [] := by decide
theorem closed : ∀ m, compatible table m → WeightedBound {bound} m := by
  exact {close_call} codes cut (by decide) checked no_residuals
#print axioms closed
end {module}
'''
    level=maxlevel+1;write(module,body,imports,level);return module,level
root=ep.parse(iter((data/(move+'.tsv')).read_text().splitlines()),config.get('parent','1RB0RC0LA---1LD---1LE---1RF------'+move))
assert root.size==config['nodes'];emit_tree(root,config.get('threshold',240),prefix)
(out/(prefix+'order.txt')).write_text('\n'.join(order)+'\n');(out/(prefix+'levels.json')).write_text(json.dumps(levels));print('generated',len(certs),'hard certs,',len(order),'modules,',len(levels),'levels; root',root.size)
