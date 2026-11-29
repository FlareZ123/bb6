#!/usr/bin/env python3
"""Reproduce a pinned disjoint Raw0 F1 sibling without searching new parameters."""
import hashlib,json,pathlib,shutil,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
out,data,tools=(pathlib.Path(p).resolve() for p in sys.argv[1:4])
config_path=pathlib.Path(sys.argv[4]).resolve()
config=json.loads(config_path.read_text())
move=config['move']; name=config['name']
out.mkdir(parents=True,exist_ok=True);data.mkdir(parents=True,exist_ok=True)
def pin(p,sha):assert hashlib.sha256(p.read_bytes()).hexdigest()==sha,p
for filename,sha in {
    'discover':'453f931a83f626d26757c219f626f838e6ed02cd2423009adc6e1983b2d21ac6',
    'ngram':'d178d6e860d6de028efca1bf0223fbd8746747deac72d43156d690c40ed6367b',
    'run42.py':'5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305',
    'minimize132.py':'d3bdc9e2bde9a5433cd015c518b9a1c854113d1c75e635ffb28016e2c6d1f1eb',
    'emit_packed132.py':'efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69',
}.items():pin(tools/filename,sha)
subprocess.run([str(tools/'discover'),'1RB0RC0LA---1LD---1LE---1RF------'+move,'6','1000','5','-','-',str(data/move)],check=True)
rows=(data/(move+'.open')).read_text().splitlines()
assert len(rows)==config['hard']
(data/'unknown.tsv').write_text(''.join(f'{i} {t}\n' for i,t in enumerate(rows)))
with (data/'unknown.tsv').open() as f,(data/'ngram.tsv').open('w') as g,(data/'misses.tsv').open('w') as h:
    subprocess.run([str(tools/'ngram'),'10'],stdin=f,stdout=g,stderr=h,check=True)
with (data/'misses.tsv').open() as f,(data/'run.tsv').open('w') as g,(data/'runmiss.tsv').open('w') as h:
    subprocess.run([sys.executable,str(tools/'run42.py')],stdin=f,stdout=g,stderr=h,check=True)
for filename,sha in config['sha256'].items():pin(data/filename,sha)
assert {int(line.split()[0]) for line in (data/'runmiss.tsv').read_text().splitlines()}=={int(i) for i in config.get('direct',{})}|{int(i) for i in config.get('asym',{})}
for module,_,_ in config.get('direct',{}).values():shutil.copyfile(here/(module+'.lean'),out/(module+'.lean'))
shutil.copyfile(here.parent/'agent50-f344-f1-onele/F1OneLEBase.lean',out/'F1OneLEBase.lean')
subprocess.run([sys.executable,str(here/'emit.py'),str(out),str(data),str(tools),str(config_path)],check=True)
root=out/('F1'+name+'.lean')
if 'root_sha256' in config:pin(root,config['root_sha256'])
else:print('NEW ROOT SHA256',hashlib.sha256(root.read_bytes()).hexdigest(),root.name)
