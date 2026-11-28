"""Group generated bank modules by source size; no certificate or theorem changes.
Run before compiling this branch. Rewrite group imports and dependency graph.
"""
from pathlib import Path
import json,re,sys
root=Path(sys.argv[1]);ns=sys.argv[2];cap=int(sys.argv[3]);count=int(sys.argv[4])
files=sorted(root.glob(f'{ns}Bank[0-9][0-9][0-9].lean'))
groups=[];cur=[];size=0
for p in files:
    n=p.stat().st_size
    if cur and (size+n>cap or len(cur)>=count):groups.append(cur);cur=[];size=0
    cur.append(p);size+=n
if cur:groups.append(cur)
mp={};D=json.loads((root/f'{ns}-build.json').read_text())
for i,group in enumerate(groups):
    name=f'{ns}BankBundle{i:03d}';imports=[];body=[]
    for p in group:
        for line in p.read_text().splitlines():
            if line.startswith('import '):
                if line not in imports:imports.append(line)
            else:body.append(line)
        mp[p.stem]=name;D.pop(p.stem)
    (root/f'{name}.lean').write_text('\n'.join(imports+body)+'\n');D[name]=[]
for p in root.glob(f'{ns}Group*.lean'):
    lines=p.read_text().splitlines();imports=[];body=[]
    for line in lines:
        if line.startswith('import '):
            m=line[7:];x='import '+mp.get(m,m)
            if x not in imports:imports.append(x)
        else:body.append(line)
    p.write_text('\n'.join(imports+body)+'\n')
    D[p.stem]=list(dict.fromkeys(mp.get(m,m) for m in D[p.stem]))
(root/f'{ns}-build.json').write_text(json.dumps(D))
print(ns,len(files),'banks ->',len(groups),'bundles', 'modules',len(D))
