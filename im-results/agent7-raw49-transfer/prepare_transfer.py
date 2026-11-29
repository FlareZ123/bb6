"""Replay exact Raw49 cuts and extend the existing child generator."""
import json,shutil,subprocess,sys
from pathlib import Path
from decode import load
D=Path(__file__).resolve().parent; OLD=D.parent/'agent7-raw49'
TRANSFER=[27,28,30,31,33,34,35,36,37,39,40,41,42,45,46,49,50,51,53,56,58,59,63,66,71,72,79,80,81,87,90,91,92,95,96,97,98,99,101,102,103,104,106,107,108,109,110,112,113,116,117,118,120,121,122,124]
LEGACY=[15,29,44,48,52,54,55,57,60,61,62,64,65,67,68,69,70,73,74,75,76,77,78,82,83,84,85,86,88,89,93,94,100,105,111,114,115,119,123]
ALL=sorted(TRANSFER+LEGACY)
assert len(ALL)==len(set(ALL))==95
def run(*args,**kw):return subprocess.run(list(map(str,args)),check=True,**kw)
def show(t):return '_'.join(t[i:i+6] for i in range(0,36,6))
def patch_gen(src):
    def replace(a,b):
        nonlocal src
        assert src.count(a)==1,a
        src=src.replace(a,b)
    replace('proven={t:v for t,v in known_proven.items() if t in set(opens)}\nassert set(opens)==set(bank)|set(proven),set(opens)-set(bank)-set(proven)',
        """extra=json.loads((root/'transfer_proven.json').read_text())
known_proven.update(extra)
proven={t:v for t,v in known_proven.items() if t in set(opens)}
late={t:v for t,v in json.loads((root/'transfer_late.json').read_text()).items() if t in set(opens)}
assert set(opens)==set(bank)|set(proven)|set(late),set(opens)-set(bank)-set(proven)-set(late)
extra_imports='\\n'.join('import '+m for m in sorted({'Raw49C80Counter' if v=='BB6.Agent7Raw49C80Counter' else v.split('.')[1] for t,v in extra.items() if t in proven}))""")
    replace('D=list(map(int,code[1:]))','D=[int(x,36) for x in code[1:]]')
    replace("        if t[1] in proven:","        if t[1] in late:\n            n,s=late[t[1]];return f'.last {n} {slot(s)}'\n        if t[1] in proven:")
    replace("\n{head}\ndef p : PartialMachine", "\n{extra_imports}\n{head}\ndef p : PartialMachine")
    return src
def prepare(w,witness,ids):
    assert ids and len(ids)==len(set(ids)) and set(ids)<=set(ALL)
    w.mkdir(parents=True,exist_ok=True);(w/'trials').mkdir(exist_ok=True)
    for f in ['sweep_recipes.jsonl','rest_sweep_recipes.jsonl','rle_recipes.jsonl']:
        shutil.copyfile(OLD/f,w/f)
    (w/'gen_child.py').write_text(patch_gen((OLD/'gen_child.py').read_text()))
    proven=json.loads((witness/'sweep_proven.json').read_text());proven.update(json.loads((witness/'rle_proven.json').read_text()))
    proven['1RB---_1RC1RF_0RD1LE_1LD1RC_1RA0LE_0RC0RE']='BB6.Agent7Raw49C80Counter'
    assert len(proven)==350
    (w/'transfer_proven.json').write_text(json.dumps(proven,sort_keys=True))
    late={show(t):(n,s) for _,t,n,s in load('late')};assert len(late)==4
    (w/'transfer_late.json').write_text(json.dumps(late,sort_keys=True))
    old=set((OLD/'bulk_far_seeds.txt').read_text().split())|set((OLD/'rest_far_seeds.txt').read_text().split())
    assert len(old)==261
    for name,bank in [('old',old),('all',old|set(load('new_winners')))]:
        (w/(name+'.seeds')).write_text('\n'.join(sorted(bank))+'\n')
    run('g++','-std=c++20','-O3',OLD/'cut.cpp','-o',w/'cut')
    run('g++','-std=c++20','-O3',D/'far_replay.cpp','-o',w/'farbank')
    run(w/'cut','1RB---_1RC---_0RD---_1LD1RC_------_------',1000,32,2,w/'r49')
    parents=(w/'r49.open').read_text().splitlines();assert len(parents)==125
    for i in ids:
        stem=w/'trials'/str(i)
        run(w/'cut',parents[i],1000,32,6,stem)
        opens=stem.with_suffix('.open').read_text().splitlines()
        data=''.join(f'{j} {t.replace("_","")}\n' for j,t in enumerate(opens))
        with stem.with_suffix('.far').open('w') as out,stem.with_suffix('.missing').open('w') as err:
            run(w/'farbank',0,w/('all.seeds' if i in TRANSFER else 'old.seeds'),input=data,text=True,stdout=out,stderr=err)
        run(sys.executable,w/'gen_child.py',i)
        print('generated exact child',i,'OPEN',len(opens),flush=True)
if __name__=='__main__':
    prepare(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),[int(x) for x in sys.argv[3:]])
