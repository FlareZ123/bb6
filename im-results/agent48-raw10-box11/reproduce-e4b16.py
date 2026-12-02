#!/usr/bin/env python3
"""Emit the source proof from the fixed E4 witness inventories, not a search.

Run inside the recovered Box11 work directory (see ci-e2-additional.sh).
"""
import argparse, base64, hashlib, importlib.util, json, pathlib, subprocess, sys, zlib
from collections import Counter

# Width-six sparse certificates contain exact packed naturals exceeding
# Python's default decimal conversion limit; these are trusted local data.
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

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

def make_conditional(prefix,B,residuals):
    """Reuse the original literal checks; thread exact residual hypotheses
    through machine-local source soundness and the checked 25-way joins."""
    ep=P(prefix+'External.lean')
    src=ep.read_text().replace('import Box11Join','import Box11Conditional',1)
    src=src.replace('open BB6Coverage','open BB6.Agent48Box11Conditional BB6Coverage',1)
    codes='['+','.join('#['+','.join(map(str,t))+']' for t in residuals)+']'
    old=f'def extCheck := ext rows\ntheorem extCheck_sound : ∀ p, extCheck p = true → ∀ m, compatible p m → DecidedBelow {B} m := fun p h m hm => ext_sound rows {B} p h m hm'
    assert old in src
    src=src.replace(old,f'def residualCodes : List (Array Nat) := {codes}\ndef extCheck := conditionalExt rows residualCodes\ntheorem extCheck_sound (m : Machine) (hr : ResidualH {B} residualCodes m) : ∀ p, extCheck p = true → compatible p m → DecidedBelow {B} m := conditionalExt_sound rows residualCodes {B} m hr')
    ep.write_text(src)
    for p in list(P('.').glob(prefix+'Shard*.lean'))+list(P('.').glob(prefix+'Join*.lean')):
        src=p.read_text().replace('open BB6Coverage','open BB6.Agent48Box11Conditional BB6Coverage',1)
        src=src.replace(f') : DecidedBelow {B} m :=',f') (hr : ResidualH {B} residualCodes m) : DecidedBelow {B} m :=')
        if 'Shard' in p.stem:
            src=src.replace(f'fastTree_sound {B} extCheck extCheck_sound ',f'fastTree_sound_at {B} extCheck m (extCheck_sound m hr) ').replace(' m hm hp\n',' hm hp\n')
        else:
            src=src.replace(f'Array (BoundRow {B})',f'Array (CondBoundRow {B} residualCodes)').replace(': joinCheck ',': condJoinCheck ').replace('  joinRows_sound ','  condJoinRows_sound ').replace(' m hm hp\n',' m hm hp hr\n')
        p.write_text(src)
    p=P(prefix+'Cover.lean')
    src=p.read_text().replace('open BB6Coverage','open BB6.Agent48Box11Conditional BB6Coverage',1).replace('theorem source_weighted ','theorem source_weighted_conditional ').replace('#print axioms source_weighted','#print axioms source_weighted_conditional')
    src=src.replace(') : BB6.Agent13BlankDelay.WeightedBound',f') (hr : ResidualH {B} residualCodes m) : BB6.Agent13BlankDelay.WeightedBound')
    src=src.replace(' m hdom hp)',' m hdom hp hr)')
    p.write_text(src)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--branch',type=int,choices=[1,2,3,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24],default=16)
    ap.add_argument('--oneRA-zip',required=True)
    ap.add_argument('--compile',action='store_true')
    ap.add_argument('--stop-after-hard',action='store_true',help='Compile common dependencies and the entire independent hard bank, then emit the prepared shard DAG')

    args=ap.parse_args()
    if args.stop_after_hard and not args.compile: ap.error('--stop-after-hard requires --compile')
    b=args.branch
    prefix=f'E4B{b}'
    stem=f'e4b{b}'
    B,nleaf,nopen,nng,nlast,nray,nfar={18:(32888,100753,8372,7732,119,55,464),21:(712,66409,3615,3524,15,3,71),8:(759,29233,1612,1561,3,2,46),22:(10548,138337,8809,8355,75,29,350),24:(5807,150385,8290,7600,122,55,477),2:(19716,40657,7270,6820,175,18,253),4:(9935,58417,5431,4759,75,42,539),20:(3341,95185,5002,3915,111,63,906),19:(15305,60625,2792,2593,22,6,171),12:(2757,63601,2654,2535,4,1,113),23:(2926,75073,4406,4275,9,9,113),1:(544,38545,1675,1579,6,2,87),3:(557,38809,1909,1819,3,1,84),10:(514,34273,1570,1446,8,8,108),13:(402,26785,1040,1006,7,6,21),14:(878,59257,2087,1971,15,1,76),15:(586,37489,999,968,8,1,22),16:(4256,33529,1277,1244,8,5,20),17:(705,40873,1673,1592,5,2,74)}[b]
    shared=load('e2_reproduce',HERE/'reproduce-e2-additional.py')
    if args.compile: shared.setup_sparse(args.oneRA_zip)
    run(sys.executable,'scan.py',4,200,b)
    leaves=json.loads(P(stem+'.json').read_text())
    late_splits={}
    if b==24:
        a=json.loads((HERE/'e4b24-stage1.json').read_text())
        c=json.loads((HERE/'e4b24-stage2.json').read_text())
        late=json.loads((HERE/'e4b24-late.json').read_text())
        g=json.loads((HERE/'e4b24-growth.json').read_text())
        assert Counter(r['kind'] for r in g)=={'sweep':26,'open':10}
        assert Counter(r['kind'] for r in late)=={'last':13,'open':36}
        raw=json.dumps(a['recipes']+c['recipes']+[(r['table'],['last',r['table'].index(25),r['step']]) for r in late if r['kind']=='last']+[(r['table'],['sweep'] if r['kind']=='sweep' else ['residual']) for r in g])
        if args.compile:
            run('lean','-j1','-o','E4B24Sweep.olean','E4B24Sweep.lean')
    elif b==2:
        a=json.loads((HERE/'e4b2-stage1.json').read_text())
        c=json.loads((HERE/'e4b2-stage2.json').read_text())
        g=json.loads((HERE/'e4b2-growth.json').read_text())
        assert Counter(r['kind'] for r in g)=={'last':5,'open':4}
        raw=json.dumps(a['recipes']+c['recipes']+[(r['table'],['last',r['table'].index(25),r['step']] if r['kind']=='last' else ['residual']) for r in g])
    elif b==4:
        a=json.loads((HERE/'e4b4-stage1.json').read_text())
        c=json.loads((HERE/'e4b4-stage2.json').read_text())
        g=json.loads((HERE/'e4b4-growth.json').read_text())
        assert Counter(r['kind'] for r in g)=={'last':10,'sweep':15,'nested':1}
        raw=json.dumps(a['recipes']+c['recipes']+[(r['table'],['last',r['table'].index(25),r['step']] if r['kind']=='last' else ['sweep']) for r in g])
        if args.compile:
            run('lean','-j1','-o','E4B4Nested.olean','E4B4Nested.lean')
            run('lean','-j1','-o','E4B4Sweep.olean','E4B4Sweep.lean')
    elif b in (1,3,12,19,20,23):
        if b==20:
            compact=json.loads(zlib.decompress(base64.b64decode((HERE/(stem+'-compact.json.zlib.b64')).read_text())))
        else:
            compact=json.loads((HERE/(stem+'-compact.json')).read_text())
        late_splits={tuple(t):s for t,s in compact.get('late_splits',[])}
        if late_splits:
            before={tuple(t):w for t,w in leaves}
            for t,s in late_splits.items():
                assert before.pop(t)[0]=='open' and t[s]==25
                for v in range(25):
                    child=t[:s]+(v,)+t[s+1:]
                    assert child not in before
                    before[child]=['open',200]
            leaves=list(before.items())
            P(stem+'.json').write_text(json.dumps(leaves,separators=(',',':')))
        rows=sorted(tuple(t) for t,w in leaves if w[0]=='open')
        assert hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()==compact['row_hash']
        codes=zlib.decompress(base64.b64decode(compact['codes']))
        assert len(codes)==len(rows)
        raw=json.dumps([(t,compact['recipes'][i]) for t,i in zip(rows,codes)])
        if args.compile and b in (1,3,12,20):
            run('lean','-j1','-o',prefix+'Sweep.olean',prefix+'Sweep.lean')
    elif b==18:
        base={tuple(t):w for t,w in json.loads((HERE/(stem+'-witnesses.json')).read_text())}
        repair=json.loads((HERE/(stem+'-repair.json')).read_text())
        late_splits={tuple(t):slot for t,slot in repair['late_splits']}
        assert len(late_splits)==2
        before={tuple(t):w for t,w in leaves}
        children=set()
        for t,slot in late_splits.items():
            assert before.pop(t)[0]=='open' and t[slot]==25
            for v in range(25):
                child=t[:slot]+(v,)+t[slot+1:]
                assert child not in before
                before[child]=['open',200]
                children.add(child)
        leaves=list(before.items())
        P(stem+'.json').write_text(json.dumps(leaves,separators=(',',':')))
        rows=repair['rows']
        special={tuple(r['table']) for r in rows if r['kind']=='special'}
        missing={tuple(r['table']) for r in rows if r['kind']=='open'}
        assert len(special)==37 and special=={t for t,w in base.items() if w[0]=='ngramx'}
        assert len(missing)==73 and missing | late_splits.keys()==set(map(tuple,json.loads((HERE/(stem+'-unresolved.json')).read_text())))
        assert children=={tuple(r['table']) for r in rows if r['kind']=='late-child'}
        assert not (missing | children) & base.keys()
        base.update((tuple(r['table']),r['recipe']) for r in rows)
        raw=json.dumps(list(base.items()))
    elif b in (8,21,22):
        base={tuple(t):w for t,w in json.loads((HERE/(stem+'-witnesses.json')).read_text())}
        repair=json.loads((HERE/(stem+'-repair.json')).read_text())['rows']
        special={tuple(r['table']) for r in repair if r['kind']=='special'}
        missing={tuple(r['table']) for r in repair if r['kind']=='open'}
        assert special=={t for t,w in base.items() if w[0]=='ngramx'}
        assert (len(special),len(missing))=={8:(2,15),21:(15,19),22:(68,54)}[b] and not missing & base.keys()
        assert missing==set(map(tuple,json.loads((HERE/(stem+'-unresolved.json')).read_text())))
        base.update((tuple(r['table']),r['recipe']) for r in repair)
        raw=json.dumps(list(base.items()))
    elif b==10:
        raw=zlib.decompress(base64.b64decode((HERE/(stem+'-witnesses.json.zlib.b64')).read_text()))
        assert hashlib.sha256(raw).hexdigest()=='823d5eff68870627142c894fd248f9626f28957c25710fee8c46f32d37d7fb5d'
    else:
        raw=(HERE/(stem+'-witnesses.json')).read_text()
    recipe={tuple(t):w for t,w in json.loads(raw)}
    if b==4:
        replacements={
          (8,22,11,4,17,13,11,1,4,25,17,2):['far',4,2,2,3,True],
          (8,22,11,4,17,13,11,15,4,25,22,17):['far',3,2,1,2,False],
          (8,23,11,4,17,13,11,16,4,21,25,6):['far',4,2,1,2,True],
          (8,23,11,4,17,13,11,8,4,21,25,6):['far',4,2,1,2,True],
        }
        assert all(recipe[t][0]=='far' for t in replacements)
        recipe.update(replacements)
    if b==21:
        P('E4B21Nested.lean').write_bytes(zlib.decompress(base64.b64decode((HERE/'E4B21Nested.lean.zlib.b64').read_text())))
        if args.compile:
            run('lean','-j1','-o','E4B21Nested.olean','E4B21Nested.lean')
    if b==22:
        # Avoid the runner-exhausting non-reflected Hard119 witness.
        hard119=(8,3,11,22,17,13,11,20,4,25,8,22)
        assert recipe[hard119]==['far',2,2,2,3,False]
        recipe[hard119]=['far',2,1,1,1,True]  # 3 states, 24 nodes, 84 events
    if b==23:
        # The previous non-reflected FAR witness at Hard100 exhausted a runner.
        # The exact same partial table admits a 5-state/26-node reflected
        # certificate (73 saturation events). Preserve all partition rows.
        hard100=(8,2,11,23,17,13,11,25,4,11,4,23)
        assert recipe[hard100]==['far',2,2,2,3,False]
        recipe[hard100]=['far',2,2,1,2,True]
    if b==14:
        replacements={
          (8,21,11,14,17,13,11,1,4,20,25,10):['far',2,2,1,2,False],
          (8,21,11,14,17,13,11,1,4,20,25,4):['far',2,2,1,2,False],
          (8,6,11,14,17,13,11,24,4,13,18,25):['far',3,2,2,3,False],
        }
        assert {t for t,w in recipe.items() if w[0]=='ngramx'}==replacements.keys()
        recipe.update(replacements)
        residual=json.loads((HERE/'e4b14-unresolved.json').read_text())
        assert len(residual)==24 and all(t.count(25)==1 for t in residual)
        assert not (set(map(tuple,residual)) & recipe.keys())
        recipe.update((tuple(t),['sweep']) for t in residual)
        if args.compile:
            run('lean','-j1','-o','E4B14Sweep.olean','E4B14Sweep.lean')
            run('lean','-j1','-o','E4B14MultiSweep.olean','E4B14MultiSweep.lean')
    opened={tuple(t) for t,w in leaves if w[0]=='open'}
    assert len(leaves)==nleaf and len(recipe)==nopen
    assert opened==recipe.keys(), (len(opened),len(opened-recipe.keys()),len(recipe.keys()-opened))
    counts=Counter(w[0] for w in recipe.values())
    assert counts=={'ngram':nng,'last':nlast,'ray':nray,'far':nfar,**({'sweep':{1:1,3:2,4:16,12:1,14:24,20:6,21:2,24:26}[b]} if b in (1,3,4,12,14,20,21,24) else {}),**({'halt':{18:2,20:1}[b]} if b in (18,20) else {}),**({'residual':{2:4,24:10}[b]} if b in (2,24) else {})},counts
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
            _,k,ncap,nmod,depth,*flags=w
            rev=bool(flags and flags[0])
            assert k in (2,3,4) or (b==22 and k==6) or (b in (18,21) and k==5)
            i=len(left);left.append(t);name=f'{prefix}Hard{i}'
            s,d,n=wide.wide_cert(t,name,k,rev,nmod,ncap,depth)
            if k in (2,3,4):
                imports=f'import OneRASparse{k}'+('\nimport FARBi' if rev else '')
                s=s.replace('import GenericSparseBlock\nimport FARBi',imports).replace('open BB6.GenericBlock',f'open BB6.Agent48Sparse{k}').replace(f'ActiveData {k-1} ','ActiveData ')
            P(name+'.lean').write_text(s)
            print(name,d,n,len(s),flush=True)
        elif w[0]=='residual':
            assert b in (2,24)
            solved.append((t,['external']))
        elif w[0]=='sweep':
            assert b in (1,3,4,12,14,20,21,24)
            solved.append((t,['external']))
        else:
            if w[0]=='ray': w[1]=bool(w[1])
            if w[0]=='last' and len(w)==3:
                assert t[w[1]]==25 and t.count(25)==1
                w=['last',w[2]]
            solved.append((t,w))
    assert len(left)==nfar and len(solved)==nopen-nfar
    P(stem+'-solve.json').write_text(json.dumps({'solved':solved,'left':left},separators=(',',':')))
    # Reuse the source-accepted emitter and exact join infrastructure. Only the
    # fixed E0 code, names and bound are changed; all proof checks remain.
    src=P('emit_e2.py').read_text()
    changes={
        'B=1000':f'B={B}',
        "prefix=f'E2B{b}'":"prefix=f'E4B{b}'",
        "f'e2b{b}.json'":"f'e4b{b}.json'",
        "f'e2b{b}-solve.json'":"f'e4b{b}-solve.json'",
        'root=make((8,25,11,b,17,13,11,25,2,25,25,25))':'root=make((8,25,11,b,17,13,11,25,4,25,25,25))',
        '(he : m (4,false) = decode 2)':'(he : m (4,false) = decode 4)',
        'source_compatible {b} 2 m hm':'source_compatible {b} 4 m hm',
    }
    for old,new in changes.items():
        assert src.count(old)==1,(old,src.count(old))
        src=src.replace(old,new)
    if late_splits:
        src=src.replace('w=discover(t,200);assert',f'w=("split",{late_splits!r}[t]) if t in {late_splits!r} else discover(t,200);assert')
    P('emit_e4.py').write_text(src)
    run(sys.executable,'emit_e4.py',b)
    if b in (1,3,4,12,14,20,21,24):
        ep=P(prefix+'External.lean')
        module='E4B14MultiSweep' if b==14 else 'E4B21Nested' if b==21 else prefix+'Sweep'
        body=ep.read_text().replace('import Box11Join\n',f'import Box11Join\nimport {module}\n',1)
        line=next(x for x in body.splitlines() if x.startswith('def rows : List NeverRow := ['))
        extra=f' ++ BB6.Agent48{module}.bank'
        if b==4:
            body=body.replace('import Box11Join\n','import Box11Join\nimport E4B4Nested\n',1)
            extra+=' ++ [⟨fromCodes #[8,2,11,4,17,13,11,23,4,25,1,23],BB6.Agent48E4B4Nested.never⟩]'
        ep.write_text(body.replace(line,line+extra))
    if b in (2,24):
        residuals=[t for t,w in recipe.items() if w[0]=='residual']
        assert len(residuals)=={2:4,24:10}[b] and all(t.count(25)==1 for t in residuals)
        make_conditional(prefix,B,residuals)
    pack=P('pack-e2.py').read_text()
    assert 'E2B' in pack
    P('pack-e4.py').write_text(pack.replace('E2B','E4B'))
    run(sys.executable,'pack-e4.py',b,'Hard',1)
    run(sys.executable,'pack-e4.py',b,'Join',8)
    h=hashlib.sha256()
    for p in sorted(P('.').glob(prefix+'*.lean')):
        h.update(p.name.encode()+b'\0'+p.read_bytes()+b'\0')
    print('SOURCE DIGEST '+prefix,h.hexdigest(),flush=True)
    if args.compile:
        for stage in ('HardPack','Shard','JoinPack'):
            n=len(list(P('.').glob(prefix+stage+'*.lean')))
            assert n>0
            run(sys.executable,'compile_e2.py',prefix,stage,0,n,2 if stage=='Shard' or (b in (2,4,24) and stage=='HardPack') else 1)
            if stage=='HardPack':
                run('lean','-j1','-o',prefix+'External.olean',prefix+'External.lean')
                if args.stop_after_hard: return
        run('lean','-j1','-o',prefix+'Cover.olean',prefix+'Cover.lean')

if __name__=='__main__':main()
