"""Continue a generated source DAG from an authenticated cancelled-run prefix.
Use only source-identical, logged, dependency-closed Lean objects. The final
root is always compiled and axiom-audited by prepare_e0_branch.sh.
"""
import concurrent.futures as cf
import os,subprocess,sys,time,shutil
from pathlib import Path
folder=Path(sys.argv[1]).resolve(); jobs=int(sys.argv[2]) if len(sys.argv)>2 else 2
names=(folder/'order.txt').read_text().splitlines(); outstanding=set(names); available=set();running={};start=time.monotonic()
sources={n:(folder/(n+'.lean')).read_text() for n in names}
imports={n:{l.split()[1] for l in sources[n].splitlines() if l.startswith('import ') and l.split()[1] in outstanding} for n in names}
heavy={n for n in names if 'import BitsetBiDFA\n' in sources[n] or len(sources[n])>300000}
env=os.environ|{'LEAN_PATH':f'{folder}:{Path("packed").resolve()}:{Path("deps").resolve()}:{Path("hardproof").resolve()}'}
lean=os.environ.get('LEAN','lean')
def compile_one(n):
    p=subprocess.run([lean,'-j1','-o',n+'.olean',n+'.lean'],cwd=folder,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (folder/(n+'.log')).write_text(p.stdout)
    return n,p.returncode,p.stdout
# A cancelled build has no root acceptance. It does have objects written by
# earlier successful Lean subprocesses. Require the exact regenerated sources
# and a completed per-module log; reject diagnostics of failed elaboration.
prior=Path(sys.argv[3]).resolve()
assert (prior/'order.txt').read_bytes()==(folder/'order.txt').read_bytes()
for n in names:
    assert (prior/(n+'.lean')).read_bytes()==(folder/(n+'.lean')).read_bytes(),n
for n in names:
    obj=prior/(n+'.olean'); log=prior/(n+'.log')
    if not (obj.is_file() and obj.stat().st_size>0 and log.is_file() and imports[n]<=available):
        continue
    report=log.read_text()
    if 'error:' in report or 'sorryAx' in report or 'declaration uses \'sorry\'' in report:
        continue
    # Copy companion object files if present, but not any source overrides.
    for p in prior.glob(n+'.olean*'):
        if p.is_file():shutil.copy2(p,folder/p.name)
    shutil.copy2(log,folder/log.name)
    available.add(n);outstanding.remove(n)
print(f'Resumed {len(available)}/{len(names)} source-identical dependency-closed modules',flush=True)
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    while outstanding or running:
        for n in names:
            if len(running)==jobs or any(x in heavy for x in running.values()):break
            if n in outstanding and imports[n]<=available:
                if n in heavy and running:break
                outstanding.remove(n);running[pool.submit(compile_one,n)]=n
        assert running,'dependency cycle'
        done,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
        for f in done:
            n=running.pop(f);_,code,out=f.result()
            if code:
                print('FAIL',n,out,flush=True);sys.exit(1)
            available.add(n)
            if len(available)%10==0 or len(available)==len(names):print(f'{len(available)}/{len(names)} in {time.monotonic()-start:.1f}s',flush=True)
            if 'axioms' in out:
                print(out,flush=True)
                if 'sorryAx' in out:sys.exit(1)
