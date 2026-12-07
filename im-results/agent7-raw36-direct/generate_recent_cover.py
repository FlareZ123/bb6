#!/usr/bin/env python3
"""Consume a pinned recent-transfer and residual run into exact semantic cuts."""
import argparse,gzip,hashlib,json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'agent7-opaque-tail-pump'))
from generate_d100_cover import generate_cover,norm,rows

def readset(p):
    v=[norm(x) for x in p.read_text().split()]
    assert len(v)==len(set(v))
    return set(v)

def hashfile(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--index',type=int,required=True)
    ap.add_argument('--census',type=Path,required=True)
    ap.add_argument('--recent',type=Path,required=True)
    ap.add_argument('--residual',type=Path)
    ap.add_argument('--extra',type=Path,action='append',default=[])
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--target',default='covered')
    ap.add_argument('--d116-exact-residual',action='store_true',
                    help='Require all D116 OPEN keys except the exact final A1 literal; emit an explicit conditional parent')
    ap.add_argument('--bound',type=int,default=0)
    ap.add_argument('--small',type=int,default=280)
    ap.add_argument('--shard',type=int,default=3000)
    a=ap.parse_args()
    g=json.load(gzip.open(a.census,'rt'));keys={norm(t) for t in g['opens']}
    assert len(keys)==len(g['opens'])
    rs=json.loads((a.recent/'summary.json').read_text())
    assert rs['census_sha256']==hashfile(a.census)
    assert rs['keys_sha256']==hashlib.sha256('\n'.join(sorted(keys)).encode()).hexdigest()
    assert rs['canonical_open']==len(keys)
    for name,key in [('found.tsv','far_sha256'),('structured.json','structured_sha256'),('remaining.txt','remaining_sha256')]:
        assert hashfile(a.recent/name)==rs[key]
    far={norm(t):['f',v] for t,v in (line.split() for line in (a.recent/'found.tsv').read_text().splitlines())}
    stack={norm(t):v for t,v in rows(a.recent/'structured.json')}
    missing=readset(a.recent/'remaining.txt')
    assert not far.keys()&stack.keys() and not (far.keys()|stack.keys())&missing
    assert far.keys()|stack.keys()|missing==keys
    assert len(far)==rs['seed_far_hits']+rs['mutated_far_hits'] and len(stack)==rs['stack_hits'] and len(missing)==rs['remaining']
    ev=far|stack
    if a.residual:
        extra={norm(t):v for t,v in rows(a.residual/'residual.json')}
        assert extra.keys()<=missing
        ev.update(extra);missing-=extra.keys()
        if (a.residual/'summary.json').exists():
            x=json.loads((a.residual/'summary.json').read_text())
            assert x['found']==len(extra) and x['remaining']==len(missing)
            assert x['input_sha256']==hashlib.sha256('\n'.join(sorted(readset(a.recent/'remaining.txt'))).encode()).hexdigest()
            assert readset(a.residual/'remaining.txt')==missing
    for extra_path in a.extra:
        extra={norm(t):v for t,v in rows(extra_path)}
        assert extra.keys()<=missing
        ev.update(extra);missing-=extra.keys()
    bound=max([a.bound,g['stats']['score']]+[v[1]+6 for v in ev.values() if v[0]=='l'])
    target='all' if a.target=='covered' and not missing else a.target
    a.out.mkdir(parents=True,exist_ok=True)
    (a.out/'missing.txt').write_text(''.join(t+'\n' for t in sorted(missing)))
    print('candidate evidence',len(ev),'unresolved',len(missing),'weighted bound',bound,flush=True)
    unresolved=None
    if a.d116_exact_residual:
        k='1RB---1RC1RE0RD1LD0LD1LE1RF0LE0RC0RA'
        assert a.index==16 and a.target=='all'
        assert norm(g['parent'])=='1RB---1RC---0RD---0LD1LE------------'
        assert len(keys)==11864 and len(ev)==11863 and missing=={k}, (len(keys),len(ev),missing)
        unresolved=(k,'D116A1RunTokens','BB6.Agent7D116A1RunTokens.table')
        print('EXPLICIT CONDITIONAL premise (not an accepted proof):',k,flush=True)
    generate_cover(g,ev,a.out,target,a.small,a.shard,index=a.index,bound=bound,unresolved=unresolved)

if __name__=='__main__':main()
