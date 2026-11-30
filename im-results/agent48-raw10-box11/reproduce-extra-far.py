#!/usr/bin/env python3
"""Source-check the ten fixed residual FAR recipes, without replaying the parent."""
import importlib.util,json,pathlib,subprocess,sys
P=pathlib.Path
D=P(__file__).resolve().parent
G=P('deps/home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated').resolve()
sys.path[:0]=[str(P.cwd()),str(G)]
spec=importlib.util.spec_from_file_location('wide',P('e2-wide.py'))
wide=importlib.util.module_from_spec(spec);sys.modules['wide']=wide;spec.loader.exec_module(wide)
for row in json.loads((D/'e4-extra-far.json').read_text())['rows']:
    k,cap,mod,depth,rev=row['params']
    name=f"ExtraFARB{row['b']}I{row['i']}"
    s,d,n=wide.wide_cert(row['table'],name,k,rev,mod,cap,depth)
    P(name+'.lean').write_text(s)
    print(name,d,n,len(s),flush=True)
    subprocess.run(['lean','-j1','-o',name+'.olean',name+'.lean'],check=True)
