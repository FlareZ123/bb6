#!/usr/bin/env python3
"""Reproduce all F0 discovery inputs from the pinned tools, then emit Lean separately."""
from pathlib import Path
import subprocess,sys,hashlib
out=Path(sys.argv[1]).resolve();tools=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
p='1RB0RC0LA---1LD---1LE---1RF------0RF'
moves=[w+d+q for q in 'ABCDEF' for w in '01' for d in 'LR']
simple={'0LA','0RA','0RB','0RC','0RD','1LD','1LE','1RB','0LF','0RE','0RF','1LF','1RE','1RF'}
rows=[(m,p[:30]+m+p[33:]) for m in moves if m not in simple and m!='1RA']
small=[(m,p[:30]+m+p[33:]) for w in '01' for d in 'LR' for q in 'ABCDEF' for m in [w+d+q] if m in simple]
def write_rows(name,rows):(out/name).write_text(''.join(m+' '+t+'\n' for m,t in rows))
write_rows('input.tsv',rows);write_rows('simple.tsv',small)
for prefix,group in [('',rows),('simple',small)]:
 for m,t in group:
  subprocess.run([str(tools/'discover'),t,'6','1000','4','-','-',str(out/(prefix+m))],check=True)
u=[t for m,_ in rows for t in (out/(m+'.open')).read_text().splitlines()]
assert len(u)==len(set(u))==1684
write_rows('unknown.tsv',[(str(i),t) for i,t in enumerate(u)])
with open(out/'unknown.tsv') as i,open(out/'ngram.tsv','w') as o,open(out/'misses.tsv','w') as e:
 subprocess.run([str(tools/'ngram'),'10'],stdin=i,stdout=o,stderr=e,check=True)
with open(out/'misses.tsv') as i,open(out/'run.tsv','w') as o,open(out/'runmiss.tsv','w') as e:
 subprocess.run([sys.executable,str(tools/'run42.py')],stdin=i,stdout=o,stderr=e,check=True)
assert [int(l.split()[0]) for l in (out/'runmiss.tsv').read_text().splitlines()]==[212,450,487,691,840,934,982]
(out/'extended.tsv').write_text('691 block 3 2 1 1 0 238\n840 block 3 2 1 2 0 817\n')
(out/'phase.tsv').write_text('212 null\n450 null\n487 [["phase", [2, 1, "11"]], ["block", [1, 2, 1, 1, 0]], 53]\n934 [["phase", [3, 1, "1"]], ["block", [1, 3, 1, 1, 0]], 107]\n982 [["phase", [2, 3, "11"]], ["block", [1, 2, 1, 1, 0]], 177]\n')
expected={'input.tsv':'9640051588dfaa67e514b97cb2834f5dfc79e46d5cc29ad6e46217563f620a54','simple.tsv':'e3d3f2b8aadb27be8448538dfa4e4a66ea8ff24823ec968c8de052bd379a136c','unknown.tsv':'20e57e544fbd1ec70d9ca6151d8837c809a917fffe4ea4c5b4c699cd30d57ba0','ngram.tsv':'3bf1b5500dbcfd04c2b87bf0c514b303717620bbe8e60fe2334dc45f8d75e327','run.tsv':'8eb16bc95e073329483b92223244d91c53d69ff6feab7e42c904cef3a81cf555','extended.tsv':'2ff8a1980b2aef9ad518339368b5da1d0b93f0a6d120efd5a9ffc08b357836e5','phase.tsv':'74bf5436d904d62934490cac5c75acd0492d45aa832c4278cead1274af4d7fc1'}
for name,sha in expected.items():
 actual=hashlib.sha256((out/name).read_bytes()).hexdigest()
 assert actual==sha,(name,actual,sha)
