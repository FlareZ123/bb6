#!/usr/bin/env python3
"""Replay frozen E2 B4/B20/B24 finite witnesses, explicitly retain unresolved cylinders.
No search; the exact conditional source theorem must pass the Lean kernel.
"""
import argparse,json,sys,pathlib,subprocess,importlib.util
from collections import Counter
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
P=pathlib.Path
HERE=P(__file__).resolve().parent
G=P('deps/home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated').resolve()
sys.path[:0]=[str(G),str(P.cwd()),str(HERE)]
from ngram import ngram
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);sys.modules[name]=mod
    spec.loader.exec_module(mod);return mod
def run(*args):subprocess.run([str(x) for x in args],check=True)
def read(n):return json.loads((HERE/n).read_text())
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--branch',type=int,choices=(4,20,24),required=True)
    ap.add_argument('--oneRA-zip',required=True)
    a=ap.parse_args();b=a.branch;prefix=f'E2B{b}';stem=f'e2b{b}'
    shared=load('e2_reproduce',HERE/'reproduce-e2-additional.py')
    helper=load('e4_emitter',HERE/'reproduce-e4b16.py')
    shared.setup_sparse(a.oneRA_zip)
    run(sys.executable,'scan.py',2,200,b)
    leaves=json.loads(P(stem+'.json').read_text())
    late={}
    extra=[]
    if b==4:
        s1=read(stem+'-stage1.json');s2=read(stem+'-stage2.json');s3=read(stem+'-stage3.json')
        recipe={tuple(t):w for t,w in s1['recipes']+s2['recipes']}
        assert set(map(tuple,s1['unknown']))=={tuple(t) for t,w in s2['recipes']}|set(map(tuple,s2['unknown']))
        for r in s3['rows']:
            assert r['table']==s2['unknown'][r['index']]
            recipe[tuple(r['table'])]=r['recipe']
        for i in (10,11,12):recipe[tuple(s2['unknown'][i])]=['sweep']
        extra.append('BB6.Agent48E2B4Nested.bank')
        run('lean','-j1','-o','E2B4Nested.olean','E2B4Nested.lean')
        for t in s2['unknown']:recipe.setdefault(tuple(t),['residual'])
        B=max(s1['max'],s2['max'],*(w[1] for w in recipe.values() if w[0] in ('last','halt')))+1
    else:
        candidate=read(stem+'-candidate.json');repair=read(stem+'-repair.json')
        recipe={tuple(t):w for t,w in candidate['recipes']}
        late={tuple(t):s for t,s in repair['late_splits']}
        before={tuple(t):w for t,w in leaves}
        for t,s in late.items():
            assert before.pop(t)[0]=='open' and t[s]==25
            for v in range(25):
                child=t[:s]+(v,)+t[s+1:]
                assert child not in before
                before[child]=['open',200]
        leaves=list(before.items())
        P(stem+'.json').write_text(json.dumps(leaves,separators=(',',':')))
        assert set(map(tuple,candidate['unknown']))==set(late)|{tuple(r['table']) for r in repair['rows'] if r['kind']=='open'}
        for r in repair['rows']:
            t=tuple(r['table']);assert t not in recipe
            recipe[t]=r['recipe'] if r['recipe'] else ['residual']
        B=max(candidate['max'],*(w[1] for w in recipe.values() if w[0] in ('last','halt')))+1
    opened={tuple(t) for t,w in leaves if w[0]=='open'}
    assert opened==recipe.keys(),(len(opened),len(recipe),len(opened-recipe.keys()),len(recipe.keys()-opened))
    residuals=[t for t,w in recipe.items() if w[0]=='residual']
    assert all(t.count(25)==1 for t in residuals)
    print('BOUND',B,'WEIGHTED',B+5,'COUNTS',Counter(w[0] for w in recipe.values()),'RESIDUAL',residuals,flush=True)
    wide=load('e2wide',P('e2-wide.py'))
    solved=[];left=[]
    for t,w in leaves:
        if w[0]!='open':continue
        w=recipe[tuple(t)]
        if w[0]=='ngram':
            c=ngram(tuple(-1 if x==25 else x for x in t),w[1],cap=100000)
            if c is None:raise RuntimeError(('ngram recipe mismatch',t,w))
            solved.append((t,['ngram',c]))
        elif w[0]=='far':
            _,k,cap,mod,depth,rev=w
            name=f'{prefix}Hard{len(left)}';left.append(t)
            assert k in (2,3,4,5,6)
            s,d,n=wide.wide_cert(t,name,k,rev,mod,cap,depth)
            if k in (2,3,4):
                imports=f'import OneRASparse{k}'+('\nimport FARBi' if rev else '')
                s=s.replace('import GenericSparseBlock\nimport FARBi',imports).replace('open BB6.GenericBlock',f'open BB6.Agent48Sparse{k}').replace(f'ActiveData {k-1} ','ActiveData ')
            P(name+'.lean').write_text(s)
        elif w[0] in ('residual','sweep'):solved.append((t,['external']))
        else:
            if w[0]=='ray':w[1]=bool(w[1])
            if w[0]=='last' and len(w)==3:assert t[w[1]]==25;w=['last',w[2]]
            solved.append((t,w))
    P(stem+'-solve.json').write_text(json.dumps({'solved':solved,'left':left},separators=(',',':')))
    src=P('emit_e2.py').read_text().replace('B=1000',f'B={B}')
    if late:src=src.replace('w=discover(t,200);assert',f'w=("split",{late!r}[t]) if t in {late!r} else discover(t,200);assert')
    P('emit_e2_conditional.py').write_text(src)
    run(sys.executable,'emit_e2_conditional.py',b)
    if b==4:
        ep=P(prefix+'External.lean');s=ep.read_text().replace('import Box11Join\n','import Box11Join\nimport E2B4Nested\n',1)
        line=next(x for x in s.splitlines() if x.startswith('def rows : List NeverRow := ['))
        ep.write_text(s.replace(line,line+' ++ '+' ++ '.join(extra)))
    helper.make_conditional(prefix,B,residuals)
    run(sys.executable,'pack-e2.py',b,'Hard',1)
    run(sys.executable,'pack-e2.py',b,'Join',8)
    n=len(list(P('.').glob(prefix+'HardPack*.lean')))
    run(sys.executable,'compile_e2.py',prefix,'HardPack',0,n,1)
    run('lean','-j1','-o',prefix+'External.olean',prefix+'External.lean')
if __name__=='__main__':main()

