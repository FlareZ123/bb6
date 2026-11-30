#!/usr/bin/env python3
"""Source-check the ten fixed residual FAR recipes, without replaying the parent."""
import importlib.util,json,pathlib,subprocess,sys
P=pathlib.Path
D=P(__file__).resolve().parent
G=P('deps/home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated').resolve()
sys.path[:0]=[str(P.cwd()),str(G)]
spec=importlib.util.spec_from_file_location('wide',P('e2-wide.py'))
wide=importlib.util.module_from_spec(spec);sys.modules['wide']=wide;spec.loader.exec_module(wide)
sharedspec=importlib.util.spec_from_file_location('shared',D/'reproduce-e2-additional.py')
shared=importlib.util.module_from_spec(sharedspec);sharedspec.loader.exec_module(shared)
shared.setup_sparse(sys.argv[2])
group=int(sys.argv[1])
groups={(2,7):1,(24,12):2,(24,13):3}
rows=sum([json.loads((D/f).read_text())['rows'] for f in ('e4-extra-far.json','e4-extra-far-final24.json')],[])
for row in rows:
    if groups.get((row['b'],row['i']),0)!=group:continue
    k,cap,mod,depth,rev=row['params']
    name=f"ExtraFARB{row['b']}I{row['i']}"
    s,d,n=wide.wide_cert(row['table'],name,k,rev,mod,cap,depth)
    if k in (2,3,4):
        imports=f'import OneRASparse{k}'+('\nimport FARBi' if rev else '')
        s=s.replace('import GenericSparseBlock\nimport FARBi',imports).replace('open BB6.GenericBlock',f'open BB6.Agent48Sparse{k}').replace(f'ActiveData {k-1} ','ActiveData ')
    P(name+'.lean').write_text(s)
    print(name,d,n,len(s),flush=True)
    subprocess.run(['lean','-j1','-o',name+'.olean',name+'.lean'],check=True)
