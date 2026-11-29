#!/usr/bin/env python3
"""Generate a checked *partial* Raw44 B1=0LB frontier using Agent16's emitter.

Requires the exact canonical tree and replay witness JSON. Output includes
the four chunked last-query certificates and three split n-gram modules.
Compile these proof dependencies in dependency order, then the generated
canonical cut. No unverified complete Cover is asserted.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'agent16-raw44'
SPLIT_IDS={126:64,153:128,154:128}
LATE_IDS={396,397,405,406}
def replace_once(s,old,new):
    if s.count(old)!=1: raise ValueError('upstream emitter changed: '+old)
    return s.replace(old,new,1)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('tree',type=Path)
    p.add_argument('bank',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--threshold',type=int,default=145)
    p.add_argument('--module-nodes',type=int,default=3000)
    p.add_argument('--strict',action='store_true',help='require no residual hard leaves and emit complete Cover')
    a=p.parse_args()
    tree,bank,out=a.tree.resolve(),a.bank.resolve(),a.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    w=json.loads(bank.read_text())
    if a.strict and w['miss']:
        p.error(f"strict Cover requested with residual IDs {[r[0] for r in w['miss']]}")
    # The exact same certificate data used by Agent16's original emitter.
    for i,t,k in w['deep']:
        if i not in SPLIT_IDS:continue
        r=json.loads(subprocess.check_output(['node','-e','const s=require(process.argv[1]); const p=process.argv[2].replaceAll("_","").match(/.../g).map(s.enc); console.log(JSON.stringify(s.ngram(p,Number(process.argv[3]),2000000)))',str(BASE/'canonical_search.cjs'),t,str(k)]))
        assert r['ok']
        (out/f'deep-{i}.json').write_text(json.dumps([i,t,k,r['edges'],r['ids']]))
        subprocess.run([sys.executable,str(HERE/'emit_split_ngram.py'),str(i),str(SPLIT_IDS[i])],cwd=out,check=True)
        ns=f'BB6.Agent35.Raw44B10LB.Split.Leaf{i}'
        w['external'].append([i,t,f'Split{i}',ns+'.table',ns+'.never'])
    w['deep']=[r for r in w['deep'] if r[0] not in SPLIT_IDS]
    for name in ['LateSupport.lean','ChunkRun.lean','Carry4.lean']:
        (out/name).write_bytes((HERE/name).read_bytes())
    subprocess.run(['node',str(HERE/'chunk_emit.cjs'),str(tree),str(out)],check=True)
    w.setdefault('bounded',[])
    for i,t,n,j in w['last']:
        if i in LATE_IDS:
            ns=f'BB6.Agent35.Raw44B10LB.Late.Leaf{i}'
            w['bounded'].append([i,t,f'Chunk{i}',ns+'.table',80621,ns+'.safe'])
    w['last']=[r for r in w['last'] if r[0] not in LATE_IDS]
    wp=out/'frontier-witnesses.json';wp.write_text(json.dumps(w))
    s=(BASE/'reproduce_b1lc.py').read_text()
    s=replace_once(s,"B=max([data['stats']['maxQuery']]+[r[2] for r in W.get('last',[])])+6","B=max([data['stats']['maxQuery']+6]+[r[2]+6 for r in W.get('last',[])]+[r[4] for r in W.get('bounded',[])])")
    s=replace_once(s,"witnessed=set(fixed)|set(cycles)|set(lasts)","bounded={t:(mod,q,C,pf) for _,t,mod,q,C,pf in W.get('bounded',[])}\n    witnessed=set(fixed)|set(cycles)|set(lasts)|set(bounded)")
    s=replace_once(s,"if kind=='u' and tab in fixed:","if kind=='u' and tab in bounded:\n                    mod,q,C,pf=bounded[tab];imports.add(mod);return f'.bounded {q} {C} {pf}'\n                if kind=='u' and tab in fixed:")
    # Keep the original helper defaults relative to its real directory.
    s=replace_once(s,"HERE = Path(__file__).resolve().parent",f"HERE = Path({str(BASE)!r})")
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'emit.py';f.write_text(s)
        subprocess.run([sys.executable,str(f),str(out),'--b1','0LB','--tree',str(tree),'--witnesses',str(wp),* ([] if a.strict else ['--allow-unresolved']),'--threshold',str(a.threshold),'--module-nodes',str(a.module_nodes)],check=True)
if __name__=='__main__':main()
