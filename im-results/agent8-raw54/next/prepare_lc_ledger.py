#!/usr/bin/env python3
"""Frozen 1LC residual replay; the resulting theorem assumes only the packed final Cover."""
import base64,gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
from emit_far import codes,partial
HERE=Path(__file__).resolve().parent
PARENT=HERE.parent
TABLE='1RB---_1RC---_0RD---_1LD0LE_---1LC_------'
LAST='1RB0RE_1RC0RC_0RD0RF_1LD0LE_1LA1LC_---0RA'

def run(*args,cwd=None,env=None):
    subprocess.run([str(x) for x in args],cwd=cwd,env=env,check=True)

def prepare(work,gen):
    work.mkdir(parents=True,exist_ok=True);gen.mkdir(parents=True,exist_ok=True)
    raw=gzip.decompress(base64.b64decode((HERE/'first-bank.json.gz.b64').read_text()))
    assert hashlib.sha256(raw).hexdigest()=='d641782fec0605a14792d2f7106dd88c2754fc86b9db37f22bbef5a4bf9d39f3'
    archive=json.loads(raw)
    for name in ['stack_search.cpp','emit_stack.py','emit_sweep.py']:
        (work/name).write_text(archive[name])
    (work/'emit_far.py').write_bytes((HERE/'emit_far.py').read_bytes())
    run('g++','-O3','-std=c++17',PARENT/'oneRD_pruned_far.cpp','-o',work/'census')
    census=work/'census-output';census.mkdir(exist_ok=True)
    run(work/'census',TABLE,PARENT/'oneRD_leancert_bank.txt',cwd=census)
    replay=work/'replay'
    run(sys.executable,HERE/'replay_lc.py',HERE/'complete-ledger.gz.b64',census/'open.txt',replay)
    run(sys.executable,HERE/'make_blocks.py',cwd=work)
    for name,old,new in [('emit_stack.py','limit=50000','limit=150000'),('emit_blocks.py','limit=150000','limit=300000')]:
        path=work/name;s=path.read_text();assert old in s;path.write_text(s.replace(old,new))
    rows=(replay/'block.tsv').read_text().splitlines()
    assert sum(x.split('\t')[0]==LAST for x in rows)==1
    (replay/'block-small.tsv').write_text('\n'.join(x for x in rows if x.split('\t')[0]!=LAST)+'\n')
    run(sys.executable,HERE/'emit_far.py',replay/'far.tsv',gen,12,'Raw54NextLCFAR')
    run(sys.executable,work/'emit_sweep.py',replay/'sweep.jsonl',gen,12,'Raw54NextLCSweep')
    run(sys.executable,work/'emit_stack.py',replay/'stack.tsv',gen,'Raw54NextLCStackAll')
    run(sys.executable,work/'emit_blocks.py',replay/'block-small.tsv',gen,'Raw54NextLCBlockAll')
    deep=(PARENT/'Raw54OneRDLassoGen.py').read_text()
    deep=deep.replace('43','6').replace('lastCandidate','last').replace('Raw54OneRDLassoChunk','Raw54NextLCDeep').replace('Raw54OneRDLassoBank','Raw54NextLCDeepBank').replace('OneRDLassoBank','NextLCDeepBank')
    (work/'emit_deep.py').write_text(deep)
    run(sys.executable,work/'emit_deep.py',replay/'deep.tsv',gen,512,env={**os.environ,'PYTHONPATH':str(PARENT)})
    return census

def emit(census,gen):
    roots=[]
    for stem,n in [('Raw54NextLCFAR',27),('Raw54NextLCSweep',55),('Raw54NextLCStackAll',46),('Raw54NextLCBlockAll',16)]:
        files=sorted(gen.glob(stem+'[0-9]*.lean'));assert len(files)==n,(stem,len(files))
        roots.extend((x.stem,'BB6.Agent8Raw54.'+x.stem,True) for x in files)
    roots.append(('Raw54NextLCDeepBank','BB6.Agent8Raw54.NextLCDeepBank',False))
    roster=(census/'open.txt').read_text().splitlines()
    assert len(roster)==1053 and len(set(roster))==1053 and LAST in roster
    s='import Raw54SortedKeys\n'+''.join('import '+m+'\n' for m,_,_ in roots)
    s+='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace BB6.Agent8Raw54.NextLCResidualLedger\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys\n'
    s+='def last : PartialMachine := '+partial(codes(LAST))+'\n'
    s+='def keys : List (List (Option Transition)) := [\n'+',\n'.join('  key ('+partial(codes(x))+')' for x in roster)+']\n'
    ks=[ns+'.keys' for _,ns,_ in roots]+['[key last]']
    ps=[('('+ns+'.covered 100000)' if arb else ns+'.covered') for _,ns,arb in roots]+['(consCovered h (emptyCovered 100000))']
    def combine(xs,op):
        if len(xs)==1:return xs[0]
        mid=len(xs)//2
        return op(combine(xs[:mid],op),combine(xs[mid:],op))
    s+='def joined : List (List (Option Transition)) := '+combine(ks,lambda a,b:'('+a+' ++ '+b+')')+'\n'
    s+='theorem exactRoster : sortedCodes keys = sortedCodes joined := by decide +kernel\n'
    s+='theorem count : keys.length = 1053 := by decide +kernel\n'
    s+='theorem coveredWith (h : Cover (WeightedBound 100000) last) : CoveredKeys 100000 keys :=\n  sortedKeysCovered exactRoster '+combine(ps,lambda a,b:'(appendCovered '+a+' '+b+')')+'\n'
    s+='#print axioms exactRoster\n#print axioms coveredWith\nend BB6.Agent8Raw54.NextLCResidualLedger\n'
    (gen/'Raw54NextLCResidualLedger.lean').write_text(s)
    print('Generated conditional ledger of',len(roster),'keys',flush=True)

if __name__=='__main__':
    work,gen=(Path(x).resolve() for x in sys.argv[1:3])
    emit(prepare(work,gen),gen)
