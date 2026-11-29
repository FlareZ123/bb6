#!/usr/bin/env python3
"""Partition a generated proof DAG into import-closed disjoint shards."""
import argparse, concurrent.futures, hashlib, json, os, subprocess
from pathlib import Path

def partition(plan, n):
    deps, costs = plan['modules'],plan['costs']
    def collect(x): return [y for d in deps[x] for y in collect(d)] + [x]
    nodes=collect(plan['root']);assert len(nodes)==len(set(nodes))==len(deps)
    target=max(max(costs.values()),sum(costs.values())//(4*n));groups=[];rest=[]
    def split(x):
        members=collect(x);cost=sum(costs[y] for y in members)
        if cost<=target or not deps[x]:groups.append((cost,members))
        else:
            for d in deps[x]:split(d)
            rest.append(x)
    split(plan['root']);shards=[[] for _ in range(n)];loads=[0]*n
    for cost,mem in sorted(groups,key=lambda g:(-g[0],g[1][-1])):
        i=min(range(n),key=lambda i:loads[i]);shards[i].extend(mem);loads[i]+=cost
    assert sorted(sum(shards,[])+rest)==sorted(nodes)
    for s in shards:
        seen=set()
        for m in s:
            assert set(deps[m])<=seen;seen.add(m)
    return {'shards':shards,'assembly':rest,'costs':loads}

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('proof',type=Path);ap.add_argument('stage');ap.add_argument('--shards',type=int,default=8);ap.add_argument('--jobs',type=int,default=1);a=ap.parse_args();p=a.proof.resolve();plan=json.loads((p/'plan.json').read_text());q=partition(plan,a.shards)
    q['source_digest']=hashlib.sha256(''.join(name+digest(p/(name+'.lean')) for name in sorted(plan['modules'])).encode()).hexdigest()
    (p/'shard-plan.json').write_text(json.dumps(q,sort_keys=True,indent=2)+'\n');print('shard costs',q['costs'],'assembly',len(q['assembly']),flush=True)
    if a.stage=='plan':return
    if a.stage=='assembly':
        for i,s in enumerate(q['shards']):
            manifest=json.loads((p/f'shard-{i}.json').read_text());assert manifest['source_digest']==q['source_digest'] and manifest['shard']==i and set(manifest['objects'])==set(s)
            for m,h in manifest['objects'].items():assert digest(p/(m+'.olean'))==h
        todo=q['assembly'];done=set(sum(q['shards'],[]))
    else:
        i=int(a.stage);todo=q['shards'][i];done=set()
    env=dict(os.environ);env['LEAN_PATH']=str(p)+':'+env.get('LEAN_PATH','')
    pending=set(todo);running={};total=len(todo)
    def compile(m):
        src=p/(m+'.lean');obj=p/(m+'.olean');log=p/(m+'.log')
        with log.open('w') as f:subprocess.run(['lean','-j1','-o',str(obj),str(src)],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
        assert obj.stat().st_size>0
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        while pending or running:
            for m in sorted(pending):
                if len(running)>=a.jobs:break
                if set(plan['modules'][m])<=done:
                    running[ex.submit(compile,m)]=m;pending.remove(m)
            assert running,'dependency deadlock'
            completed,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
            for f in completed:
                m=running.pop(f)
                try:f.result()
                except Exception:
                    print((p/(m+'.log')).read_text(),flush=True);raise
                done.add(m)
                if (total-len(pending)-len(running))%10==0:print('compiled',total-len(pending)-len(running),'/',total,flush=True)
    if a.stage=='assembly':
        root='R19LaRdRoot';compile(root);log=(p/(root+'.log')).read_text();print(log);assert "'BB6.Agent1Raw19LaRd.cover' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
    else:
        manifest={'shard':i,'source_digest':q['source_digest'],'objects':{m:digest(p/(m+'.olean')) for m in todo}}
        (p/f'shard-{i}.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
