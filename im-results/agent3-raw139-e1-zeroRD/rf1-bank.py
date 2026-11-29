#!/usr/bin/env python3
"""Partition the fixed 206 ordinary regions, coalesce leaf source modules,
and export independent original-checker audit banks."""
import sys,json,re
from pathlib import Path

NS='BB6.Agent3D0RF1Ordinary'
CAP=220000

def select(plan,shard):
    rs=json.loads(Path(plan).read_text())['ordinary_regions']
    assert len(rs)>=16
    banks=[[] for _ in range(16)]; weights=[0]*16
    for i in sorted(range(len(rs)),key=lambda i:rs[i]['nodes']+120*rs[i]['open'],reverse=True):
        j=min(range(16),key=lambda j:weights[j])
        banks[j].append(i);weights[j]+=rs[i]['nodes']+20*rs[i]['open']
    assert sorted(sum(banks,[]))==list(range(len(rs)))
    print(','.join(map(str,sorted(banks[int(shard)]))))

def coalesce(directory,ids):
    d=Path(directory)
    for i in map(int,ids.split(',')):
        root=f'D0RF1R{i}'
        files=sorted(d.glob(root+'X*.lean'),key=lambda p:(-len(p.stem),p.stem))
        files.append(d/(root+'.lean'))
        # Children always precede parent. Keep group size bounded, and
        # rewrite each old import to the group containing that module.
        groups=[];group=[];size=0
        for p in files:
            body=p.read_text()
            if group and size+len(body)>CAP:
                groups.append(group);group=[];size=0
            group.append((p,body));size+=len(body)
        if group:groups.append(group)
        names=[f'{root}Part{j:03d}' for j in range(len(groups)-1)]+[root]
        lookup={p.stem:n for n,g in zip(names,groups) for p,_ in g}
        for p in files:p.unlink()
        for n,g in zip(names,groups):
            imports=set();bodies=[]
            for p,s in g:
                for mod in re.findall(r'^import (\S+)\s*$',s,re.M):
                    dep=lookup.get(mod,mod)
                    if dep!=n:imports.add(dep)
                bodies.append(re.sub(r'^import \S+\s*\n','',s,flags=re.M))
            (d/(n+'.lean')).write_text(''.join(f'import {m}\n' for m in sorted(imports))+'\n'.join(bodies))
        print(f'{root}: {len(files)} -> {len(groups)} source modules',flush=True)

def root(directory,shard,ids):
    d=Path(directory);ids=list(map(int,ids.split(',')))
    lines=[f'import D0RF1R{i}' for i in ids]
    lines += ['set_option maxRecDepth 1000000','set_option maxHeartbeats 0',
              f'namespace {NS}', 'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent3PackedAudit BB6.Agent48PackedPrefix',
              f'theorem shard{shard}_checked : '+ ' ∧ '.join(f'(Cover (WeightedBound 8543) pR{i})' for i in ids)+' :=',
              '  '+('⟨'+', '.join(f'coverR{i}' for i in ids)+'⟩' if len(ids)>1 else f'coverR{ids[0]}'),
              f'#print axioms shard{shard}_checked',f'end {NS}']
    (d/f'D0RF1OrdinaryShard{shard}.lean').write_text('\n'.join(lines)+'\n')

def audit(log,shard):
    s=Path(log).read_text();name=f'{NS}.shard{shard}_checked'
    m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s)
    assert m or f"'{name}' does not depend on any axioms" in s
    if m:assert set(x.strip() for x in m[1].split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
    print('SOURCE-ACCEPTED',name)
if __name__=='__main__':
    {'select':select,'coalesce':coalesce,'root':root,'audit':audit}[sys.argv[1]](*sys.argv[2:])
