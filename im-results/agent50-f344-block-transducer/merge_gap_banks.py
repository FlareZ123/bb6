#!/usr/bin/env python3
"""Build a shared topological HierBlock DAG for all local gap summaries.
Each root is checked against the independent exact gap replay. The resulting
DAG is untrusted; gen_hier.py supplies the original-source kernel checker.
"""
import argparse,collections,json,subprocess,tempfile
from pathlib import Path

def parse(line):
    n,q,h,w,Q,H,W,k,c,*children=line.split()
    n,q,h,Q,H,k,c=map(int,(n,q,h,Q,H,k,c));children=list(map(int,children))
    assert len(w)==len(W)==n and len(children)==c and n>0 and n&(n-1)==0
    return (n,q,h,w,Q,H,W,k),children

def merge(summaries,replay,output):
    nodes=[];intern={};roots=[];total=0
    with tempfile.TemporaryDirectory() as td:
        d=Path(td);inp=d/'gap.in';dag=d/'gap.dag'
        for i,(q,h,w,Q,H,W,k) in enumerate(summaries):
            n=len(w);assert n==len(W) and 0<=h<n and 0<=H<n
            inp.write_text(f'{n} {h} {q} {k} {w}\n')
            subprocess.run([str(replay),str(dag),str(inp)],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True)
            local=[];last=None
            for line in dag.read_text().splitlines():
                key,child=parse(line);total+=1
                refs=tuple(local[j] for j in child)
                if key in intern:idx=intern[key]
                else:
                    idx=len(nodes);intern[key]=idx;nodes.append((key,refs))
                local.append(idx);last=key
            assert last==(n,q,h,w,Q,H,W,k),(i,last)
            roots.append(local[-1])
    keep=set();stack=roots[:]
    while stack:
        i=stack.pop()
        if i in keep:continue
        keep.add(i);stack.extend(nodes[i][1])
    counts=collections.Counter();new_ids={};level_ids={}
    with output.open('w') as f:
        for i,(key,children) in enumerate(nodes):
            if i not in keep:continue
            new_ids[i]=len(new_ids);n=key[0];level_ids[i]=counts[n];counts[n]+=1
            print(*key,len(children),*(new_ids[j] for j in children),file=f)
    info=[dict(width=nodes[i][0][0],index=level_ids[i]) for i in roots]
    print(f'raw_nodes={total} interned_nodes={len(nodes)} retained_nodes={len(keep)} levels={dict(sorted(counts.items()))} roots={len(roots)}')
    return info

def main():
    p=argparse.ArgumentParser();p.add_argument('plan',type=Path);p.add_argument('replay',type=Path);p.add_argument('dag',type=Path);p.add_argument('roots',type=Path);a=p.parse_args()
    plan=json.loads(a.plan.read_text());info=merge(plan['summaries'],a.replay.resolve(),a.dag)
    a.roots.write_text(json.dumps(info,separators=(',',':'))+'\n')
if __name__=='__main__':main()
