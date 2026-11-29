#!/usr/bin/env python3
"""Reconstruct the exact Raw0 F1=0LF certificate input."""
import sys,pathlib,subprocess,hashlib
out=pathlib.Path(sys.argv[1]); tools=pathlib.Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=True,parents=True)
table='1RB0RC0LA---1LD---1LE---1RF------0LF'
subprocess.run([str(tools/'discover'),table,'6','1000','5','-','-',str(out/'0LF')],check=True)
rows=(out/'0LF.open').read_text().splitlines()
(out/'unknown.tsv').write_text(''.join(f'{i} {x}\n' for i,x in enumerate(rows)))
assert len(rows)==414 and rows[140]=='1RB0RC0LA---1LD1RD1LE1RA1RF0LF1RC0LF'
with (out/'unknown.tsv').open() as f,(out/'ngram.tsv').open('w') as g,(out/'misses.tsv').open('w') as h:
 subprocess.run([str(tools/'ngram'),'10'],stdin=f,stdout=g,stderr=h,check=True)
with (out/'misses.tsv').open() as f,(out/'run.tsv').open('w') as g,(out/'runmiss.tsv').open('w') as h:
 subprocess.run([sys.executable,str(tools/'run42.py')],stdin=f,stdout=g,stderr=h,check=True)
assert (out/'runmiss.tsv').read_text().split()==['140',rows[140]]
for name,digest in {
 '0LF.tsv':'a2be32d9e984701e03c95fe3493a29c9cce56133caa97e52133491097d9f40a0',
 'unknown.tsv':'e143163957c7c9a9bd0d1070352f37cda4d1ebea73bab379f278156d285b5d28',
 'ngram.tsv':'cabc66810116a0845da5d1800cd965fe59f7a1ccdf918e5dfcfc35606c3e9c6a',
 'run.tsv':'30a2292d15885168e67aaa1f0b12feccf6f77e954ef3ce26afccf093bc42f4bf'
}.items():
 assert hashlib.sha256((out/name).read_bytes()).hexdigest()==digest,name
