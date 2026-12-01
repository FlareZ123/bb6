#!/usr/bin/env python3
"""Generic cut5/6 packed E0-grandchild producer; fail closed on unproved leaves.
Run inside the existing Raw132 packed-tools workspace.
"""
import argparse
from pathlib import Path
from collections import Counter
from emit_ld_sibling import base, LDEmitter

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--tag',required=True)
    p.add_argument('--prefix',required=True)
    p.add_argument('--table',required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--bound',type=int,default=100000)
    p.add_argument('--chunk',type=int,default=1500)
    p.add_argument('--hard-map',type=Path)
    a=p.parse_args()
    tag=a.tag
    rows=iter(Path(tag+'.tsv').read_text().splitlines())
    root=base.parse(rows,a.table)
    assert next(rows,None) is None
    ids={t:int(i) for i,t in (l.split() for l in Path(tag+'-input.txt').read_text().splitlines())}
    certs={}
    for kind,suffix in [('ngram','.ngram'),('run','.run'),('ngram','.extra-ngram')]:
        for line in Path(tag+suffix).read_text().splitlines():
            i,*row=line.split();i=int(i)
            assert i not in certs
            certs[i]=(kind,row)
    remaining={int(i):t for i,t in (l.split() for l in Path(tag+'.final').read_text().splitlines())}
    print('parent',root.table,'cut',root.cut,'nodes',root.size,'deciders',dict(Counter(k for k,_ in certs.values())),'hard',len(remaining),flush=True)
    mapped={}
    if a.hard_map and a.hard_map.is_file():
        for line in a.hard_map.read_text().splitlines():
            i,t,module,theorem=line.split()
            i=int(i)
            assert i not in mapped
            mapped[i]=t
            assert ids[t]==i and i not in certs
            certs[i]=('hard',(module,theorem))
    assert remaining==mapped,('unproved or stale literal roster',remaining,mapped)
    assert set(certs)==set(ids.values()),set(certs)^set(ids.values())
    e=LDEmitter(a.out,a.prefix,a.bound,a.chunk,certs,ids)
    files=e.root(root)
    (a.out/'order.txt').write_text('\n'.join(files)+'\n')
    print('generated modules',len(files),flush=True)

if __name__=='__main__':main()
