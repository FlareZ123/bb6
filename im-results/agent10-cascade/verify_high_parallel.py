#!/usr/bin/env python3
"""Generate untrusted trace, check independent shards, join in the kernel."""
import argparse, concurrent.futures, json, os, pathlib, re, shutil, subprocess
ROOTS=[pathlib.Path('im-results')/d for d in [
    'agent10-cascade','agent7-cascade-odd-fibers','agent7-cascade-forward',
    'agent44-746-fanin','agent44-746-rank','agent7-746-bitsweep']]
BASE=pathlib.Path('high-parallel')
GEN=BASE/'generated'
DEP=BASE/'deps'
SHARDS=BASE/'shards'
ALLOWED={'propext','Classical.choice','Quot.sound'}
ROOT_THEOREM='BB6.Agent10.AffineSplit.Generated.sharded_root_cutoff_cert'

def run(cmd,env=None):
    r=subprocess.run([str(x) for x in cmd],env=env,text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout,flush=True)
    r.check_returncode()
    if 'sorryAx' in r.stdout or 'uses sorry' in r.stdout:
        raise RuntimeError('source uses sorry')
    return r.stdout

def manifest():
    info=dict(line.split('=',1) for line in (GEN/'manifest.txt').read_text().splitlines())
    if info.get('mode') not in ('high-only','endpoint-stitched'):
        raise RuntimeError('wrong certificate mode')
    return info

def modules():
    names=(GEN/'modules.txt').read_text().splitlines()
    if not names or names[-1]!='AffineGeneratedRoot' or len(names)!=len(set(names)):
        raise RuntimeError('bad generated module list')
    for i,name in enumerate(names[:-1]):
        if name!='AffineGeneratedShard'+str(i):raise RuntimeError('noncanonical shard list')
    if len(names)!=int(manifest()['modules']):raise RuntimeError('module count mismatch')
    return names

def prepare(steps,chunk_arg,expected):
    parts=str(chunk_arg).split(':')
    if len(parts) not in (1,2):raise ValueError('chunk must be CHUNK or CHUNK:ENDPOINT_SHARD')
    chunk=int(parts[0])
    endpoint=len(parts)==2
    shard=int(parts[1]) if endpoint else max(8192,chunk)
    if not 1<=steps<=10000000 or not 1<=chunk<=8192 or not chunk<=shard<=65536:
        raise ValueError('invalid root step/chunk/shard bound')
    if endpoint and (steps+shard-1)//shard<4:
        raise ValueError('endpoint mode requires at least four shards for four-job workflow')
    GEN.mkdir(parents=True,exist_ok=True)
    DEP.mkdir(parents=True,exist_ok=True)
    done=set();active=set()
    env={**os.environ,'LEAN_PATH':':'.join(map(str,ROOTS))}
    def build(name):
        if name in done:return
        rel=pathlib.Path(*name.split('.')).with_suffix('.lean')
        path=next((r/rel for r in ROOTS if (r/rel).is_file()),None)
        if path is None:return
        if name in active:raise RuntimeError('import cycle: '+name)
        active.add(name)
        for line in path.read_text().splitlines():
            m=re.match(r'^\s*import\s+([^/]+)',line)
            if m:
                for dep in m[1].split():build(dep)
        print('BUILD',path,flush=True)
        run(['lean','-o',path.with_suffix('.olean'),path],env)
        obj=DEP/rel.with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(path.with_suffix('.olean'),obj)
        active.remove(name);done.add(name)
    build('HighSharded')
    print('Dependency closure:',sorted(done),flush=True)
    exe=BASE/'generator'
    run(['g++','-O3','-std=c++20',ROOTS[0]/'generate_high_sharded.cpp',
         '-lgmpxx','-lgmp','-o',exe])
    run([exe,steps,chunk,shard,GEN]+(['endpoint'] if endpoint else []))
    exe.unlink()
    info=manifest()
    if int(info['steps'])!=steps or (expected and int(info['level'])!=expected):
        raise RuntimeError('generated manifest mismatch')
    modules()
    print('PREPARED',json.dumps(info,sort_keys=True),flush=True)

def env():
    return {**os.environ,'LEAN_PATH':str(GEN)+':'+str(DEP)}

def check(group,groups):
    if not 0<=group<groups<=8:raise ValueError('invalid parallel group')
    SHARDS.mkdir(parents=True,exist_ok=True)
    names=modules()[:-1][group::groups]
    if not names:raise RuntimeError('empty group')
    def one(name):
        print('CHECK SHARD',name,flush=True)
        run(['lean','-o',SHARDS/(name+'.olean'),GEN/(name+'.lean')],env())
        print('CHECKED',name,flush=True)
    workers=min(4,len(os.sched_getaffinity(0)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(one,names))
    print('PASS group',group,'of',groups,'shards',len(names),flush=True)

def finish():
    names=modules()
    for name in names[:-1]:
        if not (GEN/(name+'.olean')).is_file():raise RuntimeError('missing checked shard '+name)
    root=GEN/(names[-1]+'.lean')
    s=run(['lean','-o',root.with_suffix('.olean'),root],env())
    tag="'"+ROOT_THEOREM+"' depends on axioms: ["
    lines=[line for line in s.splitlines() if line.startswith(tag) and line.endswith(']')]
    if len(lines)!=1 or set(x.strip() for x in lines[0][len(tag):-1].split(',') if x.strip())-ALLOWED:
        raise RuntimeError('root axiom audit failed')
    print('PASS: independently checked root cutoff',json.dumps(manifest(),sort_keys=True),flush=True)

def main():
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest='mode',required=True)
    prep=sub.add_parser('prepare')
    prep.add_argument('--steps',type=int,required=True)
    prep.add_argument('--chunk',required=True)
    prep.add_argument('--expected',type=int,default=0)
    ck=sub.add_parser('check')
    ck.add_argument('--group',type=int,required=True)
    ck.add_argument('--groups',type=int,required=True)
    sub.add_parser('finish')
    a=p.parse_args()
    if a.mode=='prepare':prepare(a.steps,a.chunk,a.expected)
    elif a.mode=='check':check(a.group,a.groups)
    else:finish()

if __name__=='__main__':main()
