#!/usr/bin/env python3
"""Emit the source proof from the fixed E4B16 witness inventory, not a search.

Run inside the recovered Box11 work directory (see ci-e2-additional.sh).
"""
import argparse, hashlib, importlib.util, json, pathlib, subprocess, sys
from collections import Counter

P=pathlib.Path
HERE=P(__file__).resolve().parent
G=P('deps/home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated').resolve()
sys.path.insert(0,str(G))
sys.path.insert(0,str(P.cwd()))
from ngram import ngram

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[name]=mod
    spec.loader.exec_module(mod)
    return mod

def run(*args):
    subprocess.run([str(x) for x in args],check=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--oneRA-zip',required=True)
    ap.add_argument('--compile',action='store_true')
    args=ap.parse_args()
    shared=load('e2_reproduce',HERE/'reproduce-e2-additional.py')
    if args.compile: shared.setup_sparse(args.oneRA_zip)
    run(sys.executable,'scan.py',4,200,16)
    leaves=json.loads(P('e4b16.json').read_text())
    recipe={tuple(t):w for t,w in json.loads((HERE/'e4b16-witnesses.json').read_text())}
    opened={tuple(t) for t,w in leaves if w[0]=='open'}
    assert len(leaves)==33529 and len(recipe)==1277
    assert opened==recipe.keys(), (len(opened),len(opened-recipe.keys()),len(recipe.keys()-opened))
    counts=Counter(w[0] for w in recipe.values())
    assert counts=={'ngram':1244,'last':8,'ray':5,'far':20},counts
    wide=load('e4wide',P('e2-wide.py'))
    solved=[];left=[]
    for t,w in leaves:
        if w[0]!='open': continue
        w=recipe[tuple(t)]
        if w[0]=='ngram':
            k=w[1]
            c=ngram(tuple(-1 if x==25 else x for x in t),k,cap=100000)
            if c is None: raise RuntimeError(('source ngram recipe mismatch',t,k))
            solved.append((t,['ngram',c]))
        elif w[0]=='far':
            _,k,ncap,nmod,depth=w
            assert k==2
            i=len(left);left.append(t);name=f'E4B16Hard{i}'
            s,d,n=wide.wide_cert(t,name,k,False,nmod,ncap,depth)
            s=s.replace('import GenericSparseBlock\nimport FARBi','import OneRASparse2').replace('open BB6.GenericBlock','open BB6.Agent48Sparse2').replace('ActiveData 1 ','ActiveData ')
            P(name+'.lean').write_text(s)
            print(name,d,n,len(s),flush=True)
        else:
            if w[0]=='ray': w[1]=bool(w[1])
            solved.append((t,w))
    assert len(left)==20 and len(solved)==1257
    P('e4b16-solve.json').write_text(json.dumps({'solved':solved,'left':left},separators=(',',':')))
    # Reuse the source-accepted emitter and exact join infrastructure. Only the
    # fixed E0 code, names and bound are changed; all proof checks remain.
    src=P('emit_e2.py').read_text()
    changes={
        'B=1000':'B=4256',
        "prefix=f'E2B{b}'":"prefix=f'E4B{b}'",
        "f'e2b{b}.json'":"f'e4b{b}.json'",
        "f'e2b{b}-solve.json'":"f'e4b{b}-solve.json'",
        'root=make((8,25,11,b,17,13,11,25,2,25,25,25))':'root=make((8,25,11,b,17,13,11,25,4,25,25,25))',
        '(he : m (4,false) = decode 2)':'(he : m (4,false) = decode 4)',
        'source_compatible {b} 2 m hm':'source_compatible {b} 4 m hm',
    }
    for a,b in changes.items():
        assert src.count(a)==1,(a,src.count(a))
        src=src.replace(a,b)
    P('emit_e4.py').write_text(src)
    run(sys.executable,'emit_e4.py',16)
    pack=P('pack-e2.py').read_text()
    assert 'E2B' in pack
    P('pack-e4.py').write_text(pack.replace('E2B','E4B'))
    run(sys.executable,'pack-e4.py',16,'Hard',1)
    run(sys.executable,'pack-e4.py',16,'Join',8)
    h=hashlib.sha256()
    for p in sorted(P('.').glob('E4B16*.lean')):
        h.update(p.name.encode()+b'\0'+p.read_bytes()+b'\0')
    print('SOURCE DIGEST E4B16',h.hexdigest(),flush=True)
    if args.compile:
        for stage in ('HardPack','Shard','JoinPack'):
            n=len(list(P('.').glob('E4B16'+stage+'*.lean')))
            assert n>0
            run(sys.executable,'compile_e2.py','E4B16',stage,0,n,2 if stage=='Shard' else 1)
            if stage=='HardPack':
                run('lean','-j1','-o','E4B16External.olean','E4B16External.lean')
        run('lean','-j1','-o','E4B16Cover.olean','E4B16Cover.lean')

if __name__=='__main__':main()
