#!/usr/bin/env python3
"""Transfer the latest solved Raw36 witness families to a fresh direct census.

Perform cheap exact FAR replay, frequency-ordered regular-stack replay on the
complement, then the finite one-edge FAR mutation shell on the smaller residue.
Discovery only: all returned witnesses still need original-source Lean checks.
"""
import argparse, gzip, hashlib, json, subprocess, sys, time
from collections import Counter
from itertools import product
from multiprocessing import Pool
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'agent7-raw36-b1le'))
from stack_candidates import replay
from recover import far_codes
from scan_structured import seeds as historic_seeds

MOVES=[''.join(x) for x in product('01','LR','ABCDEF')]
PATS=None

def norm(t):
    raw=t.replace('_','')
    assert len(raw)==36 and all(raw[i:i+3]=='---' or
        raw[i] in '01' and raw[i+1] in 'LR' and raw[i+2] in 'ABCDEF'
        for i in range(0,36,3))
    return '_'.join(raw[i:i+6] for i in range(0,36,6))

def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def rows(p):
    data=json.loads(p.read_text())
    return data.items() if isinstance(data,dict) else data

def read_far(p):
    lines=[line.split() for line in p.read_text().splitlines() if line.strip()]
    result={norm(t):c for t,c in lines}
    assert len(result)==len(lines)
    return result

def write_far(p, d):
    p.write_text(''.join(f'{t}\t{c}\n' for t,c in sorted(d.items())))

def write_json(p, d):
    p.write_text(json.dumps(d,separators=(',',':'))+'\n')

def initialize(specs):
    global PATS
    PATS=specs

def try_one(table):
    raw=table.replace('_','')
    p=tuple(raw[i:i+3] for i in range(0,36,3))
    for spec in PATS:
        v=[*spec,None]
        try:
            _,n,_,_,_,_=replay(p,v)
        except (AssertionError, IndexError, ValueError, MemoryError, ZeroDivisionError):
            continue
        v[-1]=n
        return table,v
    return table,None

def scan_struct(keys, specs, workers):
    if not keys: return {}
    found={}
    with Pool(workers,initializer=initialize,initargs=(specs,)) as pool:
        for i,(t,v) in enumerate(pool.imap_unordered(try_one,sorted(keys),chunksize=4),1):
            if v is not None:found[t]=v
            if i%250==0:print('stack',i,'/',len(keys),'hits',len(found),flush=True)
    return found

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--index',type=int,required=True)
    ap.add_argument('--census',type=Path,required=True)
    ap.add_argument('--far-seed',type=Path,action='append',default=[])
    ap.add_argument('--stack-seed',type=Path,action='append',default=[])
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=4)
    ap.add_argument('--historic-limit',type=int,default=30)
    ap.add_argument('--maxd',type=int,default=3)
    a=ap.parse_args()
    out=a.out;out.mkdir(parents=True,exist_ok=True)
    data=json.loads(gzip.decompress(a.census.read_bytes()))
    assert data['parent']=='1RB---_1RC---_0RD---_0LD'+MOVES[a.index]+'_------_------'
    keys={norm(t) for t in data['opens']}
    assert len(keys)==len(data['opens'])==data['stats']['open']
    (out/'tables.txt').write_text('\n'.join(sorted(keys))+'\n')
    codes=set(far_codes())
    for file in a.far_seed: codes.update(read_far(file).values())
    (out/'seeds.txt').write_text('\n'.join(sorted(codes))+'\n')
    print('FAR seed replay',len(keys),'tables',len(codes),'codes',flush=True)
    source=HERE.parent/'agent18-raw36-d112-far'/'seed_reuse.cpp'
    subprocess.run(['g++','-std=c++17','-O3',str(source),'-o',str(out/'seed_reuse')],check=True)
    with (out/'seed-far.tsv').open('w') as f:
        subprocess.run([str(out/'seed_reuse'),str(out/'tables.txt'),str(out/'seeds.txt')],stdout=f,check=True)
    far=read_far(out/'seed-far.tsv')
    assert far.keys()<=keys
    # Empirical winners from recent direct cylinders take precedence over
    # generic historic parameters. Frequency is a scheduling heuristic only.
    count=Counter()
    for file in a.stack_seed:
        for _,v in rows(file):
            if v and v[0] in ('n','r','m','p','x','a'):
                count[json.dumps(v[:-1],separators=(',',':'))]+=1
    for k in (2,3,4,5,6):count[json.dumps(['n',k],separators=(',',':'))]+=1
    hist,_=historic_seeds(a.historic_limit)
    for spec in hist: count[json.dumps(spec,separators=(',',':'))]+=1
    specs=[json.loads(k) for k,n in sorted(count.items(),key=lambda x:(-x[1],x[0]))]
    write_json(out/'stack-motifs.json',specs)
    residual=keys-far.keys()
    print('stack transfer',len(residual),'tables',len(specs),'motifs',flush=True)
    stack=scan_struct(residual,specs,a.workers)
    assert stack.keys()<=residual
    write_json(out/'structured.json',sorted(stack.items()))
    residual-=stack.keys()
    (out/'pre-mutation.txt').write_text('\n'.join(sorted(residual))+'\n')
    print('FAR mutation shell',len(residual),'tables',flush=True)
    mutated={}
    if residual:
        source=HERE.parent/'agent29-raw36'/'far_recover.cpp'
        subprocess.run(['g++','-std=c++17','-O3',str(source),'-o',str(out/'far_recover')],check=True)
        with (out/'mutated.tsv').open('w') as f,(out/'mutation.log').open('w') as err:
            subprocess.run([str(out/'far_recover'),str(out/'pre-mutation.txt'),str(out/'seeds.txt'),str(a.maxd)],stdout=f,stderr=err,check=True)
        mutated=read_far(out/'mutated.tsv')
        assert mutated.keys()<=residual
    seed_count=len(far)
    far.update(mutated)
    residual-=mutated.keys()
    assert not far.keys()&stack.keys()
    assert set(far)|set(stack)|residual==keys
    write_far(out/'found.tsv',far)
    (out/'remaining.txt').write_text('\n'.join(sorted(residual))+'\n')
    report={'parent':data['parent'],'cut':data['cut'],'census_nodes':data['stats']['nodes'],
            'bound_candidate':data['stats']['score'],'canonical_open':len(keys),
            'census_sha256':digest(a.census),
            'keys_sha256':hashlib.sha256('\n'.join(sorted(t.replace('_','') for t in keys)).encode()).hexdigest(),
            'far_seed_count':len(codes),'seed_far_hits':seed_count,'stack_motifs':len(specs),
            'stack_hits':len(stack),'mutated_far_hits':len(mutated),'remaining':len(residual),
            'stack_kinds':dict(Counter(v[0] for v in stack.values())),
            'inputs':{str(p):digest(p) for p in a.far_seed+a.stack_seed},
            'far_sha256':digest(out/'found.tsv'),'structured_sha256':digest(out/'structured.json'),
            'remaining_sha256':digest(out/'remaining.txt'),
            'status':'candidate evidence; independent original-source Lean gate required'}
    (out/'summary.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps(report,indent=2,sort_keys=True),flush=True)

if __name__=='__main__':main()
