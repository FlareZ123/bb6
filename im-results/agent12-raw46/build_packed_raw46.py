#!/usr/bin/env python3
"""Check each generated source module with Lean; retain independent roots."""
import concurrent.futures as cf
import json,os,subprocess,sys,time
from pathlib import Path

def main():
    dirs=[Path(d).resolve() for d in sys.argv[1:]]
    items={};done=set();pending=set()
    for p in dirs:
        plan=json.loads((p/'plan.json').read_text())
        for m,deps in plan['modules'].items():items[(p,m)]={(p,d) for d in deps}
        for root in p.glob('*Root.lean'):items[p,root.stem]={(p,plan['root'])}
    pending=set(items);running={};failed=set();start=time.monotonic()
    def compile(item):
        p,m=item;env=dict(os.environ);env['LEAN_PATH']=str(p)+':'+env.get('LEAN_PATH','')
        log=p/(m+'.log')
        t=time.monotonic()
        with log.open('w') as f:
            subprocess.run(['lean','-j1','-o',m+'.olean',m+'.lean'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
        assert (p/(m+'.olean')).stat().st_size>0
        return time.monotonic()-t
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','4'))) as ex:
        while pending or running:
            for item in sorted(pending):
                if items[item]&failed:
                    pending.remove(item);failed.add(item);print('BLOCKED',item,flush=True)
                elif items[item]<=done and len(running)<ex._max_workers:
                    pending.remove(item);running[ex.submit(compile,item)]=item
            if not running:
                if pending:continue
                break
            completed,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
            for f in completed:
                p,m=running.pop(f)
                try:
                    t=f.result();done.add((p,m));print('OK',m,round(t,1),'done',len(done),'/',len(items),flush=True)
                except Exception as e:
                    failed.add((p,m));print('FAILED',m,e,(p/(m+'.log')).read_text()[-6000:],flush=True)
    print('elapsed',round(time.monotonic()-start,1),'done',len(done),'failed',len(failed),flush=True)
    if failed:raise SystemExit(1)
if __name__=='__main__':main()
