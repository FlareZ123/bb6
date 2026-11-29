#!/usr/bin/env python3
"""Generate exact D19 Cover proof modules from the pinned core pipeline.
Every generated object is untrusted until kernel compilation succeeds.
"""
import json,re,subprocess,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve();code=int(sys.argv[2]);B=int(sys.argv[3]);dossier=Path(sys.argv[4]).resolve();pipe=root/'pipeline';d=root/f'd19c{code}';src=d/'src';src.mkdir(parents=True,exist_ok=True);ns=f'D19C{code}';batch=2
fast=dossier.parent/'d6-pipeline'
d10=dossier.parent/'d10-pipeline'
# E0, not C1, is the next queried slot. Both discovery and exact proof-tree reconstruction must use it.
census=pipe/'cert_census.cpp';s=census.read_text();assert s.count('p[5]=child')==1;s=s.replace('p[5]=child','p[8]=child');census.write_text(s)
subprocess.run(['g++','-O3','-std=c++17',str(census),'-o',str(pipe/'cert_census')],check=True)
def run(*args,**kw):subprocess.run([str(x) for x in args],check=True,**kw)
# Discovery may exit on unresolved leaves; the explicit resolution list must match each open table.
result=subprocess.run([sys.executable,str(pipe/'discover.py'),'19',str(code),str(d)])
recipes=[l.split() for l in (d/'recipes.tsv').read_text().splitlines()];extra=dossier/f'c{code}-resolutions.tsv';res={}
if extra.exists():res={int(a[0]):a for a in map(str.split,extra.read_text().splitlines()) if a}
opens={int(a[0]):a[-1] for a in recipes if a[1]=='open'}
assert opens=={i:a[-1] for i,a in res.items()},(opens,res)
assert result.returncode==bool(opens),(result.returncode,opens)
assert not json.loads((d/'late.json').read_text()),'unexpected legacy covered leaves'
normal=d/'ordinary.tsv';normal.write_text(''.join(' '.join(a)+'\n' for a in recipes if a[1] in ('ng','block')))
with (d/'certs.jsonl').open('w') as f:run(pipe/'strong_emit',normal,stdout=f)
run(sys.executable,pipe/'emit_lean.py',d/'certs.jsonl',src,batch,ns)
# Switch large-window n-gram certificates to sparse finite sets before merging modules.
sys.path.insert(0,str(fast));from emit_ngram_sparse import emit
for line in (d/'certs.jsonl').open():
 c=json.loads(line)
 if c['type']!='ng' or c['k']<10:continue
 p=src/f'{ns}Bank{(c["id"]-1)//batch:03d}.lean';s=p.read_text();i=c['id'];s,n=re.subn(rf'namespace H{i}\n.*?\nend H{i}\n',lambda _:emit(c),s,flags=re.S);assert n==1
 if not s.startswith('import NGramSparseEdges\n'):s='import NGramSparseEdges\n'+s
 p.write_text(s)
# Generate exact first-arrival and cycle proofs, then mark those exceptional leaves covered.
args=[sys.executable,d10/'gen_late_general.py',d,src,B]
if extra.exists():args.append(extra)
run(*args)
late={str(int(a[0])):f'{ns}.H{int(a[0])}' for a in recipes if a[1] in ('hole','cycle','open')};(d/'late.json').write_text(json.dumps(late))
# The common generator already covers exceptional leaves by semantic theorem.
# Use the new namespace and bound; the root and all partition logic are unchanged.
s=(pipe/'gen_tree_general.py').read_text();s=s.replace('B=3000','B=int(sys.argv[8])').replace('WeightedBound 3000','WeightedBound {B}')
s=s.replace('BB6.Agent6D1Late.{name}p BB6.Agent6D1Late.{name}cover','{name}.ctr {name}.cover');assert '{name}.ctr {name}.cover' in s
old='p=[7,24,11,24,14,c,v,13,24,24,24,24]';assert old in s
s=s.replace(old,'p=[7,24,11,24,14,24,v,13,c,24,24,24]')
p=pipe/'gen_tree_d19.py';p.write_text(s);run(sys.executable,p,d/f'tree-19-{code}.txt',src,384,19,code,batch,d/'late.json',B)
run(sys.executable,pipe/'group_chunks.py',src,ns,4)
run(sys.executable,fast/'patch_packed.py','Direct',*sorted(src.glob(f'{ns}Group*.lean')))
run(sys.executable,fast/'merge_banks.py',src,ns,24000,6)
# Grouping discards chunk imports; add exactly the required semantic late-leaf dependencies.
graph=src/f'{ns}-build.json';g=json.loads(graph.read_text())
for p in sorted(src.glob(f'{ns}Group*.lean')):
 ids=set(map(int,re.findall(rf'{ns}\.H(\d+)\.cover',p.read_text())))
 deps=[f'{ns}Late{i}' for i in sorted(ids)];g[p.stem]+=deps
 if deps:p.write_text(''.join('import '+m+'\n' for m in deps)+p.read_text())
for p in src.glob(f'{ns}Late*.lean'):g[p.stem]=[]
graph.write_text(json.dumps(g));print(ns,'modules',len(g),'late proofs',len(late))
