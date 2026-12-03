#!/usr/bin/env python3
"""Check the frozen E2/B22 candidate inventory, including both new late first holes."""
import argparse, importlib.util, json, pathlib, sys
from collections import Counter

P=pathlib.Path
HERE=P(__file__).resolve().parent
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[name]=mod
    spec.loader.exec_module(mod)
    return mod
e4=load('e4_emitter',HERE/'reproduce-e4b16.py')
shared=e4.load('e2_reproduce',HERE/'reproduce-e2-additional.py')
run=e4.run

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--oneRA-zip',required=True)
    ap.add_argument('--stop-after-hard',action='store_true')
    a=ap.parse_args()
    b=22
    prefix='E2B22'
    B=27048
    shared.setup_sparse(a.oneRA_zip)
    run(sys.executable,'scan.py',2,200,b)
    leaves=json.loads(P('e2b22.json').read_text())
    c=json.loads((HERE/'e2b22-candidate.json').read_text())
    repair=json.loads((HERE/'e2b22-repair.json').read_text())
    assert c['root']==[8,25,11,22,17,13,11,25,2,25,25,25]
    recipe={tuple(t):w for t,w in c['recipes']}
    assert len(recipe)==len(c['recipes'])
    assert {tuple(t) for t,_ in c['unknown']}=={tuple(r['table']) for r in repair['rows']}
    for r in repair['rows']:
        t=tuple(r['table'])
        assert t not in recipe and t.count(25)==1 and 0 not in t
        recipe[t]=r['recipe']
    assert len(leaves)==52753
    assert {tuple(t) for t,w in leaves if w[0]=='open'}==recipe.keys()
    assert Counter(w[0] for w in recipe.values())=={'ngram':5816,'far':258,'last':35,'ray':19}
    wide=e4.load('e2wide',P('e2-wide.py'))
    solved=[];left=[]
    for t,w in leaves:
        if w[0]!='open':continue
        w=recipe[tuple(t)]
        if w[0]=='ngram':
            cert=e4.ngram(tuple(-1 if x==25 else x for x in t),w[1],cap=100000)
            assert cert is not None, t
            solved.append((t,['ngram',cert]))
        elif w[0]=='far':
            _,k,cap,mod,depth,rev=w
            assert k in (2,3,4)
            i=len(left);left.append(t);name=f'{prefix}Hard{i}'
            s,d,n=wide.wide_cert(t,name,k,rev,mod,cap,depth)
            s=s.replace('import GenericSparseBlock\nimport FARBi',f'import OneRASparse{k}'+ ('\nimport FARBi' if rev else '')).replace('open BB6.GenericBlock',f'open BB6.Agent48Sparse{k}').replace(f'ActiveData {k-1} ','ActiveData ')
            P(name+'.lean').write_text(s)
            print(name,d,n,len(s),flush=True)
        else:
            if w[0]=='ray':w[1]=bool(w[1])
            solved.append((t,w))
    assert len(left)==258 and len(solved)==5870
    P('e2b22-solve.json').write_text(json.dumps({'solved':solved,'left':left},separators=(',',':')))
    src=P('emit_e2.py').read_text()
    assert src.count('B=1000')==1
    P('emit_e2_b22.py').write_text(src.replace('B=1000',f'B={B}'))
    run(sys.executable,'emit_e2_b22.py',b)
    run(sys.executable,'pack-e2.py',b,'Hard',1)
    run(sys.executable,'pack-e2.py',b,'Join',8)
    for stage in ('HardPack','Shard','JoinPack'):
        n=len(list(P('.').glob(prefix+stage+'*.lean')))
        assert n>0
        run(sys.executable,'compile_e2.py',prefix,stage,0,n,2 if stage=='Shard' else 1)
        if stage=='HardPack':
            run('lean','-j1','-o',prefix+'External.olean',prefix+'External.lean')
            if a.stop_after_hard:return
    run('lean','-j1','-o',prefix+'Cover.olean',prefix+'Cover.lean')

if __name__=='__main__':main()
