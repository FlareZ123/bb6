#!/usr/bin/env python3
"""Source-bound, import-closed proof shards; assembly consumes checked objects."""
import argparse, hashlib, importlib.util, json, os, subprocess
from pathlib import Path

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('proof',type=Path)
    ap.add_argument('stage')
    ap.add_argument('--shards',type=int,default=12)
    a=ap.parse_args()
    p=a.proof.resolve()
    upstream=Path(__file__).resolve().parent.parent/'agent1-multiparent-cut/raw19-0la-0rd/build_mixed.py'
    spec=importlib.util.spec_from_file_location('partitioner',upstream)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    plan=json.loads((p/'plan.json').read_text())
    q=mod.partition(plan,a.shards)
    root=next(p.glob('*Root.lean'))
    files=sorted(p.glob('*.lean'))+sorted((p.parent/'new').glob('*.lean'))
    source_digest=hashlib.sha256(''.join(f'{f.name}:{digest(f)}\n' for f in files).encode()).hexdigest()
    q['source_digest']=source_digest
    (p/'shard-plan.json').write_text(json.dumps(q,sort_keys=True,indent=2)+'\n')
    print('shard costs',q['costs'],'assembly modules',len(q['assembly']),flush=True)
    if a.stage=='plan':return
    if a.stage=='assembly':
        for i,s in enumerate(q['shards']):
            m=json.loads((p/f'shard-{i}.json').read_text())
            assert m['shard']==i and m['source_digest']==source_digest and set(m['objects'])==set(s)
            for n,h in m['objects'].items():assert digest(p/(n+'.olean'))==h
        todo=q['assembly'];done=set(sum(q['shards'],[]))
    else:
        i=int(a.stage);todo=q['shards'][i];done=set()
    env=dict(os.environ);env['LEAN_PATH']=str(p)+':'+env['LEAN_PATH']
    def compile(n):
        src=p/(n+'.lean');obj=p/(n+'.olean');log=p/(n+'.log')
        with log.open('w') as f:
            r=subprocess.run(['lean','-j1','-o',obj.name,src.name],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
        if r.returncode:
            print(log.read_text(),flush=True);r.check_returncode()
        assert obj.stat().st_size>0
    for j,n in enumerate(todo):
        assert set(plan['modules'][n])<=done
        compile(n);done.add(n)
        if (j+1)%10==0:print('compiled',j+1,'/',len(todo),flush=True)
    if a.stage=='assembly':
        assert done==set(plan['modules'])
        compile(root.stem);log=(p/(root.stem+'.log')).read_text();print(log)
        prefix=root.stem.removesuffix('Root')
        assert f"'BB6.Agent12Packed.{prefix}.cover' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
    else:
        manifest={'shard':i,'source_digest':source_digest,'objects':{n:digest(p/(n+'.olean')) for n in todo}}
        (p/f'shard-{i}.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
