#!/usr/bin/env python3
"""Generate untrusted trace, check independent shards, join in the kernel."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, shutil, subprocess, zipfile
ROOTS=[pathlib.Path('im-results')/d for d in [
    'agent10-cascade','agent7-cascade-odd-fibers','agent7-cascade-forward',
    'agent44-746-fanin','agent44-746-rank','agent7-746-bitsweep']]
BASE=pathlib.Path('high-parallel')
GEN=BASE/'generated'
DEP=BASE/'deps'
SHARDS=BASE/'shards'
ALLOWED={'propext','Classical.choice','Quot.sound'}
ROOT_THEOREM='BB6.Agent10.AffineSplit.Generated.sharded_root_cutoff_cert'
EXTENSION_THEOREM='BB6.Agent10.AffineSplit.ExtensionMillion.sharded_root_cutoff_cert'
PRIOR=BASE/'prior'
ACCEPTED_DIGEST='fc2ad5127da5d8501bfe058e453bda5690ddb9e55e1ef5eb0ee020ff5bcfbc5b'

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
    if info.get('mode') not in ('high-only','endpoint-stitched','endpoint-extension'):
        raise RuntimeError('wrong certificate mode')
    return info

def modules():
    names=(GEN/'modules.txt').read_text().splitlines()
    stem='AffineExtension' if manifest()['mode']=='endpoint-extension' else 'AffineGenerated'
    if not names or names[-1]!=stem+'Root' or len(names)!=len(set(names)):
        raise RuntimeError('bad generated module list')
    for i,name in enumerate(names[:-1]):
        if name!=stem+'Shard'+str(i):raise RuntimeError('noncanonical shard list')
    if len(names)!=int(manifest()['modules']):raise RuntimeError('module count mismatch')
    return names

def restore_accepted_prefix():
    # The previously accepted full proof artifact is an immutable, digest-
    # pinned dependency, not an external numerical claim or a fresh oracle.
    archive=pathlib.Path(os.environ['AGENT10_ACCEPTED_PREFIX_ZIP'])
    with archive.open('rb') as f:
        digest=hashlib.file_digest(f,'sha256').hexdigest()
    if digest!=ACCEPTED_DIGEST:
        raise RuntimeError('accepted prefix archive digest mismatch')
    PRIOR.mkdir(parents=True,exist_ok=False)
    with zipfile.ZipFile(archive) as z:
        z.extractall(PRIOR)
    pg=PRIOR/'generated'
    info=dict(line.split('=',1) for line in (pg/'manifest.txt').read_text().splitlines())
    if any(info.get(k)!=v for k,v in {'mode':'endpoint-stitched','steps':'1000000',
           'level':'776018','modules':'32','chunk':'512','shard':'32768'}.items()):
        raise RuntimeError('accepted prefix manifest mismatch')
    names=(pg/'modules.txt').read_text().splitlines()
    if names!=['AffineGeneratedShard'+str(i) for i in range(31)]+['AffineGeneratedRoot']:
        raise RuntimeError('accepted prefix inventory mismatch')
    if any(not (pg/(name+ext)).is_file() for name in names for ext in ('.lean','.olean')):
        raise RuntimeError('accepted prefix source/object missing')
    if not (PRIOR/'deps'/'HighSharded.olean').is_file():
        raise RuntimeError('accepted dependency closure missing')
    # No need to keep a second copy of the shard objects. The generated
    # directory is the exact accepted import closure from the joined run.
    if (PRIOR/'shards').is_dir():
        shutil.rmtree(PRIOR/'shards')
    print('RESTORED accepted prefix run 46843859535 artifact 15585927686',flush=True)

def prepare(steps,chunk_arg,expected):
    parts=str(chunk_arg).split(':')
    if len(parts) not in (1,2,3):raise ValueError('chunk must be CHUNK[:ENDPOINT_SHARD[:1000000]]')
    chunk=int(parts[0])
    endpoint=len(parts)>=2
    shard=int(parts[1]) if endpoint else max(8192,chunk)
    offset=int(parts[2]) if len(parts)==3 else 0
    if len(parts)==3 and offset!=1000000:
        raise ValueError('unsupported accepted-prefix offset')
    if not offset<steps<=10000000 or not 1<=chunk<=8192 or not chunk<=shard<=65536:
        raise ValueError('invalid root step/chunk/shard bound')
    if endpoint and (steps-offset+shard-1)//shard<4:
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
    if offset:
        restore_accepted_prefix()
    else:
        build('HighSharded')
        print('Dependency closure:',sorted(done),flush=True)
    exe=BASE/'generator'
    run(['g++','-O3','-std=c++20',ROOTS[0]/'generate_high_sharded.cpp',
         '-lgmpxx','-lgmp','-o',exe])
    run([exe,steps,chunk,shard,GEN]+(['endpoint'] if endpoint else [])+([offset] if offset else []))
    exe.unlink()
    info=manifest()
    if int(info['steps'])!=steps or int(info.get('offset',0))!=offset or (expected and int(info['level'])!=expected):
        raise RuntimeError('generated manifest mismatch')
    modules()
    print('PREPARED',json.dumps(info,sort_keys=True),flush=True)

def env():
    paths=[GEN,DEP]
    if manifest()['mode']=='endpoint-extension':
        paths.extend([PRIOR/'generated',PRIOR/'deps'])
    return {**os.environ,'LEAN_PATH':':'.join(map(str,paths))}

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
    theorem=EXTENSION_THEOREM if manifest()['mode']=='endpoint-extension' else ROOT_THEOREM
    tag="'"+theorem+"' depends on axioms: ["
    # Lean pretty-prints long qualified theorem names over multiple lines.
    # Require exactly one complete, name-bound axiom list, not a single line.
    matches=re.findall(r'^'+re.escape(tag)+r'([^\[\]]*)\][ \t]*$',s,re.MULTILINE)
    if s.count(tag)!=1 or len(matches)!=1 or set(x.strip() for x in matches[0].split(',') if x.strip())-ALLOWED:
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
