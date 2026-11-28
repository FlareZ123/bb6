"""Discover substitute block-FAR certificates for large n-gram witnesses.
The output remains untrusted until its generated Lean declarations compile.
Usage: python alt_large.py ROOT C1 [C1 ...] from the extracted core pipeline.
"""
import json,subprocess,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
pipe=Path(__file__).resolve().parent
for code in map(int,sys.argv[2:]):
    w=root/f'd6c{code}'; ns=f'D6C{code}'
    certs=[json.loads(x) for x in (w/'certs.jsonl').open()]
    cand=[c for c in certs if c['type']=='ng' and len(c['states'])>1000]
    (w/'alt.in').write_text(''.join(str(c['id'])+' '+','.join(map(str,c['p']))+'\n' for c in cand))
    with (w/'alt.out').open('w') as f:
        subprocess.run([str(pipe/'altblock'),str(w/'alt.in')],stdout=f,check=True)
    lines=(w/'alt.out').read_text().splitlines()
    usable=[x for x in lines if x.split()[1]=='block']
    (w/'alt-usable.out').write_text(''.join(x+'\n' for x in usable))
    with (w/'alt.jsonl').open('w') as f:
        subprocess.run([str(pipe/'strong_emit'),str(w/'alt-usable.out')],stdout=f,check=True)
    subprocess.run([sys.executable,str(pipe/'replace_alt.py'),str(w),ns,'2'],check=True)
    print(f'C{code} {len(usable)}/{len(cand)} alternatives')
