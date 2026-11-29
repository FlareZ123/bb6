"""Usage: python prepare_banks.py CENSUS_DIR D110_FOUND_TSV D110_STRUCTURED_JSON OUTDIR
Run discover.cjs for 0..23 first. Outputs are discovery data, not kernel proofs.
"""
import hashlib,json,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'agent7-raw36-b1le'))
from stack_candidates import replay
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read_tsv(p): return dict(line.split('\t',1) for line in p.read_text().splitlines())
census,farbank,structbank,out=map(Path,sys.argv[1:])
assert sha(farbank)=='ed56aa2f9f27a140ad580d3b6f88a8bcfc70a5479eb32fdb29489663b0bdad67'
assert sha(structbank)=='a56b0a2558ee5576ce2de4f40069a39349d06e10764ea4aec70a29ed2c9c5560'
out.mkdir(parents=True,exist_ok=True)
opens=[]
for i in range(24): opens+=json.loads((census/f'kid{i:02}.json').read_text())['opens']
assert len(opens)==len(set(opens))==60104
(out/'opens.txt').write_text('\n'.join(sorted(opens))+'\n')
assert sha(out/'opens.txt')=='584ea84f4f6594949996c04c132eead34de829d56a8e7ddba234385d10502630'
seeds=sorted(set(read_tsv(farbank).values()))
assert len(seeds)==441
(out/'seeds.txt').write_text('\n'.join(seeds)+'\n')
subprocess.run(['g++','-O3','-std=c++17',str(HERE.parent/'agent18-raw36-d112-far'/'seed_reuse.cpp'),'-o',str(out/'seed_reuse')],check=True)
with (out/'far.tsv').open('w') as f:
    subprocess.run([str((out/'seed_reuse').resolve()),str(out/'opens.txt'),str(out/'seeds.txt')],stdout=f,check=True)
far=read_tsv(out/'far.tsv')
assert len(far)==58657
params=sorted({tuple(v[:-1]) for _,v in json.loads(structbank.read_text())})
assert len(params)==27
structured={}
for t in sorted(set(opens)-set(far)):
    flat=t.replace('_','')
    p=tuple(flat[j:j+3] for j in range(0,36,3))
    for spec in params:
        v=[*spec,None]
        try: _,n,*_=replay(p,v)
        except (AssertionError,IndexError,ValueError,MemoryError,ZeroDivisionError): continue
        v[-1]=n
        structured[t]=v
        break
assert len(structured)==1368
with (out/'structured.tsv').open('w') as f:
    for t,v in structured.items(): f.write(t+'\t'+json.dumps(v)+'\n')
new={}
for name in ['new-structured42.tsv','new-structured25.tsv','compressed-hard16.tsv','compressed-hard6.tsv']:
    for t,s in read_tsv(HERE/name).items():
        assert t not in new
        v=json.loads(s)
        flat=t.replace('_','')
        replay(tuple(flat[j:j+3] for j in range(0,36,3)),v)
        new[t]=v
assert len(new)==75
with (out/'new.tsv').open('w') as f:
    for t,v in sorted(new.items()): f.write(t+'\t'+json.dumps(v)+'\n')
cycles={
'1RB0RF_1RC---_0RD1RA_0LD0LE_1RA1LE_1LD0RA':[0,265,True,-9],
'1RB1LD_1RC0RB_0RD0RF_0LD0LE_1RA1LE_---0LB':[146,416,True,-6],
'1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0RD':[144,406,True,-6]}
(out/'cycles.json').write_text(json.dumps(cycles,indent=2)+'\n')
closed=set(far)|set(structured)|set(new)|set(cycles)
assert len(closed)==58657+1368+75+3==60103
assert closed<=set(opens)
remaining=sorted(set(opens)-closed)
assert remaining==['1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0LD']
(out/'remaining.txt').write_text('\n'.join(remaining)+'\n')
print('Candidate partition:',len(far),len(structured),len(new),len(cycles),'remaining',remaining)
