#!/usr/bin/env python3
"""Reproduce the deterministic discovery and source generation for Raw0 F1=1LE."""
import hashlib,pathlib,shutil,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
out,data,tools=(pathlib.Path(s).resolve() for s in sys.argv[1:4])
out.mkdir(parents=True,exist_ok=True)
data.mkdir(parents=True,exist_ok=True)
def pin(path,digest):
    assert hashlib.sha256(path.read_bytes()).hexdigest()==digest,path
for name,sha in {
    'discover':'453f931a83f626d26757c219f626f838e6ed02cd2423009adc6e1983b2d21ac6',
    'run42.py':'5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305',
    'minimize132.py':'d3bdc9e2bde9a5433cd015c518b9a1c854113d1c75e635ffb28016e2c6d1f1eb',
    'emit_packed132.py':'efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69',
}.items():pin(tools/name,sha)
subprocess.run([str(tools/'discover'),'1RB0RC0LA---1LD---1LE---1RF------1LE','6','1000','5','-','-',str(data/'1LE')],check=True)
rows=(data/'1LE.open').read_text().splitlines()
assert len(rows)==827
assert rows[414]=='1RB0RC0LA---1LD1RD1LE1RA1RF0LE0RC1LE'
assert rows[432]=='1RB0RC0LA---1LD1RD1LE1RA1RF0LE1LD1LE'
(data/'unknown.tsv').write_text(''.join(f'{i} {x}\n' for i,x in enumerate(rows)))
with (data/'unknown.tsv').open() as f,(data/'ngram.tsv').open('w') as g,(data/'misses.tsv').open('w') as h:
    subprocess.run([str(tools/'ngram'),'10'],stdin=f,stdout=g,stderr=h,check=True)
with (data/'misses.tsv').open() as f,(data/'run.tsv').open('w') as g,(data/'runmiss.tsv').open('w') as h:
    subprocess.run([sys.executable,str(tools/'run42.py')],stdin=f,stdout=g,stderr=h,check=True)
assert [line.split() for line in (data/'runmiss.tsv').read_text().splitlines()]==[['414',rows[414]],['432',rows[432]]]
for name,sha in {
    '1LE.tsv':'4ee5b4fcba3bf7c155d41197ed30ba209d94e5262a309a019f535e83f043c164',
    'unknown.tsv':'6eac1b42b9fdb1ad6b9e44d1e38eff4c274f41b76a564e19044fd3ee058e8d64',
    'ngram.tsv':'afca0ad38ee381c4dc8167d694dbdf3e5452dc0e3b5ef04440596eb9d5f7aab8',
    'run.tsv':'942c29409779c81f38410bd008bd1f68c0c0c2a0a1f36e83eee1ef5a7c5c3733',
    'runmiss.tsv':'94ca6524375ba92f92eca5c2a84cfc7abc0731726172c897d0edd4c6a52f4ff3',
}.items():pin(data/name,sha)
for name in ['F1OneLEBase.lean','F1OneLE432.lean','F1OneLE414.lean']:
    shutil.copyfile(here/name,out/name)
subprocess.run([sys.executable,str(here/'emit.py'),str(out),str(data),str(tools)],check=True)
pin(out/'F1OneLE.lean','32135e02d3ed86c976ebbafdda5a3aeb91fa9d8e192d5ad466ef7131f89fbf26')
