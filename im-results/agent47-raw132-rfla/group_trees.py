"""Pack consecutive, topologically sorted tree source modules into larger files.
Definitions and theorem statements remain identical. Only module imports change.
"""
from pathlib import Path
import re,sys

def pack(folder, max_chars=90000):
    names=(folder/'order.txt').read_text().splitlines()
    sources={n:(folder/(n+'.lean')).read_text() for n in names}
    groups=[]; cur=[];size=0
    for n in names:
        if re.search(r'Tree[0-9]+$',n):
            if cur and size+len(sources[n])>max_chars:
                groups.append(cur);cur=[];size=0
            cur.append(n);size+=len(sources[n])
        else:
            if cur:groups.append(cur);cur=[];size=0
            groups.append([n])
    if cur:groups.append(cur)
    mapping={n:g[0] if len(g)==1 else g[0]+'Pack' for g in groups for n in g}
    new=[]
    for group in groups:
        name=mapping[group[0]];new.append(name);imports=set();bodies=[];header=footer=None
        for n in group:
            s=sources[n];lines=s.splitlines(keepends=True)
            imports.update(mapping.get(l.split()[1],l.split()[1]) for l in lines if l.startswith('import '))
            if len(group)==1:
                content=''.join(l for l in lines if not l.startswith('import '));break
            begin=next(i for i,l in enumerate(lines) if l==f'namespace {n}\n')
            thishead=''.join(l for l in lines[:begin] if not l.startswith('import '));thisfoot=lines[-1]
            if header is None:header,footer=thishead,thisfoot
            else:assert (header,footer)==(thishead,thisfoot)
            bodies.append(''.join(lines[begin:-1]))
        else:content=header+''.join(bodies)+footer
        imports.discard(name)
        (folder/(name+'.lean')).write_text(''.join(f'import {m}\n' for m in sorted(imports))+content)
    for n in names:
        if n not in new:(folder/(n+'.lean')).unlink()
    (folder/'order.txt').write_text('\n'.join(new)+'\n')
    print('packed',len(names),'modules into',len(new),flush=True)

if __name__=='__main__':pack(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 90000)
