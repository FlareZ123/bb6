import sys,subprocess,os,time,re,concurrent.futures
from pathlib import Path
out=Path(sys.argv[1]);deps=sys.argv[2:];files={p.stem:p for p in out.glob('*.lean')};todo={p.stem:p for p in files.values() if not p.with_suffix('.olean').exists()};done=set(files)-set(todo);env=os.environ|{'LEAN_PATH':':'.join(['.','deps',str(out),*deps])};jobs={m:[x for x in re.findall(r'^import (\w+)',p.read_text(),re.M) if x in files] for m,p in files.items()}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
 running={}
 def work(m):
  p=files[m];start=time.monotonic();r=subprocess.run([os.environ.get('LEAN','lean'),'-o',str(p.with_suffix('.olean')),str(p)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);print(m,r.returncode,round(time.monotonic()-start,2),r.stdout.decode(),flush=True);return r.returncode
 while todo or running:
  for m in sorted(todo):
   if len(running)>=2:break
   if all(d in done for d in jobs[m]):running[pool.submit(work,m)]=m;del todo[m]
  if not running:raise ValueError(f'blocked: {todo}')
  for f in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
   m=running.pop(f)
   if f.result():raise SystemExit(1)
   done.add(m)
