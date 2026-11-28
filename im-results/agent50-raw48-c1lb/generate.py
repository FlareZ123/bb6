"""Generate a semantically sharded Raw48 child coverage proof.
Every leaf and every canonical split is independently kernel-checked in Lean.
Usage: python generate.py OUTPUT_DIR [--tree-dir cached-enumeration-dir]
"""
from pathlib import Path
from itertools import product
from collections import Counter
import argparse, json, sys, hashlib, subprocess, base64, zlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'agent31-three-hole-tnf'))
from generate_four_hole import masks,slot,move
import generate_sweeps as one

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('output',type=Path)
    ap.add_argument('--tree-dir',type=Path)
    ap.add_argument('--spec',type=Path,default=ROOT/'spec.json')
    ap.add_argument('--node-limit',type=int,default=350)
    args=ap.parse_args(); O=args.output.resolve();O.mkdir(parents=True,exist_ok=True)
    spec=json.loads(args.spec.read_text()); B=spec['bound']; CUT=spec['cut']; N=args.node_limit
    STEM=spec.get('stem','Raw48C1LB'); NS='BB6.Agent50'+STEM; child_move=spec.get('move','1LB')
    assert spec['parent']=='1RB---_1RC---_0RD'+child_move+'_1LD1LC_------_------'
    assert CUT==4+(child_move[2]=='E')
    MOVES=[w+d+q for w,d,q in product('01','LR','ABCDEF')]
    tree_dir=args.tree_dir.resolve() if args.tree_dir else O
    if not args.tree_dir:
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT.parent/'agent19-raw40-cut/enumerate_canon.cpp'),'-o',str(O/'enumerate')],check=True)
        subprocess.run([str(O/'enumerate'),spec['parent']],cwd=O,check=True)
    assert hashlib.sha256((tree_dir/'open.txt').read_bytes()).hexdigest()==spec['canonical_open_sha256']
    TREE=json.loads((tree_dir/'tree.json').read_text()); opens=(tree_dir/'open.txt').read_text().splitlines()
    chars='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz'
    if 'index' not in spec:
        # Reconstruct witness assignments from the supplied small exact DFA bank.
        # Every subsequent FAR certificate is checked by the Lean kernel.
        excluded=set(spec['pumps']) | {int(i) for i in spec.get('proofs',{})}
        bankfile=O/(STEM+'.bank');bankfile.write_text('\n'.join(spec['bank'])+'\n')
        exe=O/'farbank'
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT/'farbank.cpp'),'-o',str(exe)],check=True)
        inp=''.join(f'{i} {t}\n' for i,t in enumerate(opens) if i not in excluded)
        res=subprocess.run([str(exe),str(bankfile)],input=inp,text=True,capture_output=True,check=True)
        ids={int(i):v for i,v in map(str.split,res.stdout.splitlines())}
        assert set(ids)==set(range(len(opens)))-excluded
        assert all(v!='-' for v in ids.values())
        FAR={s:ids.get(i,'-') for i,s in enumerate(opens)}
    else:
        width=spec.get('index_width',1)
        encoded=spec['index']
        if spec.get('index_encoding')=='zlib-base64':
            encoded=zlib.decompress(base64.b64decode(encoded,validate=True)).decode('ascii')
        assert len(encoded)==width*len(opens)==width*len(set(opens))
        indices=[sum(chars.index(c)*62**(width-1-j) for j,c in enumerate(encoded[i:i+width])) for i in range(0,len(encoded),width)]
        FAR={s:spec['bank'][k] for s,k in zip(opens,indices)}
    HARD={s:int(i) for i,s in spec['hard'].items()} if 'hard' in spec else {s:i for i,s in enumerate(opens) if FAR[s]=='-'}
    assert set(HARD)=={s for s,a in FAR.items() if a=='-'}
    assert all(opens[i]==s for s,i in HARD.items())
    ns=NS+'Pumps';pumpmod=STEM+'Pumps'
    PUMP=spec.get('pumps',[305,317,470,478,556])
    PROOF={355:('BB6.Agent50Raw48CounterPair.table false','BB6.Agent50Raw48CounterPair.never false'),395:('BB6.Agent50Raw48CounterPair.table true','BB6.Agent50Raw48CounterPair.never true'),900:('BB6.Agent50Raw48Counter900.table','BB6.Agent50Raw48Counter900.never')}
    if 'proofs' in spec: PROOF={int(k):tuple(v) for k,v in spec['proofs'].items()}
    if spec.get('wide_sweep'):
        from wide_sweep import candidate as discover
    else:
        discover=one.candidate
    pumpcode=['import SweepPumping','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option linter.unusedVariables false',f'namespace {ns}','open BB6Coverage BB6Coverage.Agent31Pump']
    for i in PUMP:
        s=opens[i]; p=one.parse(s); ans=discover(p,one.concrete_events(p,spec.get('sweep_steps',3000)));assert ans is not None,s
        code,info=one.generate(i,p,ans);pumpcode.append(code);print('pump',i,info,flush=True)
        PROOF[i]=(f'{ns}.M{i}.table',f'{ns}.M{i}.never')
    pumpcode.append(f'end {ns}');(O/(pumpmod+'.lean')).write_text('\n\n'.join(pumpcode)+'\n')
    assert set(PROOF)==set(HARD.values())
    base=STEM+'Base';out=STEM+'Data'
    mods={};count=0;stats=Counter();sizes={}
    HEAD=f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent10CanonicalAudit BB6.Agent50Raw48SemanticCut
'''
    def emit(name,imports,body):
        mods[name]=(imports,body)
    def leaf(t):
        tag,*v=t;stats[tag]+=1
        if tag=='cycle':
            e,k,r,b=v;return f'.cycle {e} {k} {str(r).lower()} ({b})'
        if tag=='last':
            n,s=v;return f'.last {n} {slot(s)}'
        if tag=='open':
            s=v[0];a=FAR[s]
            if a=='-':
                p,h=PROOF[HARD[s]];return f'.proven ({p}) ({h})'
            rev=int(a[0]);d,D,L,R,z=masks(one.parse(s),rev,[int(ch,36) for ch in a[1:]])
            return f'.far {str(bool(rev)).lower()} {d} ⟨0,{D},{L},{R},{z}⟩'
        raise ValueError(t)
    def size(t,cut):
        v=1+sum(size(x,cut+(j%6==cut)) for j,x in enumerate(t[3]) if j%6<=cut) if t[0]=='split' else 1
        sizes[id(t)]=v;return v
    def build(t,cut):
        if t[0]!='split':return leaf(t)
        stats['split']+=1;n,s,k=t[1:]
        return f'.split {n} {slot(s)} (byMove [\n'+',\n'.join(build(x,cut+(j%6==cut)) if j%6<=cut else '.last 0 (0,false)' for j,x in enumerate(k))+'])'
    def expr(path):
        a='parent'
        for s,j in path:a=f'(refine {a} {slot(s)} (some {move(MOVES[j])}))'
        return a
    base_body='''def route : List PathEntry := (path.take 3) ++ [(5,(3,true),⟨true,false,2⟩),(6,(2,true),⟨true,false,1⟩)]
abbrev parent : PartialMachine := (pathEnd root 2 route).1
theorem parent_path : FirstHolePath parent 4 := by
  have h := pathOK_sound root 2 route FirstHolePath.root (by decide)
  exact h
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  pathEnd_nohalt root 2 route firstOneCylinder_no_assigned_halt
theorem parent_support : TNFSupport parent 4 := by
  have h0 := firstOneCylinder_tnf_support
  have h1 := refine_support root (1,false) ⟨true,true,2⟩ 2 3 h0 (by decide) (by decide) (by decide)
  have h2 := refine_support _ (2,false) ⟨false,true,3⟩ 3 4 h1 (by decide) (by decide) (by decide)
  have h3 := refine_support _ (3,false) ⟨true,false,3⟩ 4 4 h2 (by decide) (by decide) (by decide)
  have h4 := refine_support _ (3,true) ⟨true,false,2⟩ 4 4 h3 (by decide) (by decide) (by decide)
  exact refine_support _ (2,true) ⟨true,false,1⟩ 4 4 h4 (by decide) (by decide) (by decide)
'''
    base_body=base_body.replace('⟨true,false,1⟩',move(child_move)).replace('FirstHolePath parent 4','FirstHolePath parent '+str(CUT)).replace('TNFSupport parent 4','TNFSupport parent '+str(CUT)).replace(' 4 4 h4',' 4 '+str(CUT)+' h4')
    emit(base,['Raw48SemanticCut',pumpmod]+spec.get('proof_modules',['Raw48CounterPair','Raw48Counter900']),base_body)
    size(TREE,CUT)
    def generate(t,cut,path):
        nonlocal count
        i=count;count+=1;name=f'{STEM}Node{i:05}';tn=f'tree{i:05}';hn=f'closed{i:05}';pn=f'p{i:05}'
        p=expr(path)
        if sizes[id(t)]<=N:
            body=f'''abbrev {pn} : PartialMachine := {p}
private def {tn} : Audit := {build(t,cut)}
theorem {hn} : Certified {B} {pn} {cut} := checked_sound {tn} (by decide)
'''
            emit(name,[base],body);return name,hn
        assert t[0]=='split';stats['split']+=1;step,s,kids=t[1:];rs=[]
        for j,x in enumerate(kids):rs.append(generate(x,cut+(j%6==cut),path+[(s,j)]) if j%6<=cut else None)
        body=f'''abbrev {pn} : PartialMachine := {p}
theorem {hn} : Certified {B} {pn} {cut} := by
  apply split_sound (n := {step}) (s := {slot(s)})
  · decide
  · intro mv hmv
    rcases mv with ⟨w,r,q⟩
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases w <;> cases r
'''
        for q,w,r in product(range(6),range(2),range(2)):
            x=rs[12*w+6*r+q];body+=f'    · exact {x[1]}\n' if x else f'    · change {q} ≤ {cut} at hmv; omega\n'
        emit(name,[x[0] for x in rs if x],body);return name,hn
    root,hn=generate(TREE,CUT,[])
    assert stats==Counter(spec['stats']),(stats,spec['stats'])
    emit(out,[root],f'''theorem all_completions : ∀ m, compatible parent m → WeightedBound {B} m :=
  {hn} parent_root parent_nohalt parent_support (by decide)
theorem cover : Cover (WeightedBound {B}) parent := .leaf parent all_completions
#print axioms all_completions
#print axioms cover
''')
    def write(name,imports,body):
        (O/(name+'.lean')).write_text(''.join('import '+x+'\n' for x in imports)+HEAD+body+f'\nend {NS}\n')
    write(base,*mods[base]);nodes=[x for x in mods if x not in (base,out)];groups=[];chunk=[];total=0
    for x in nodes:
        n=len(mods[x][1].encode())
        if chunk and (total+n>70000 or len(chunk)>=45):groups.append(chunk);chunk=[];total=0
        chunk.append(x);total+=n
    if chunk:groups.append(chunk)
    mapto={x:f'{STEM}Group{i:04}' for i,g in enumerate(groups) for x in g};names={}
    for i,g in enumerate(groups):
        name=f'{STEM}Group{i:04}';deps=sorted({base}|{mapto[y] for x in g for y in mods[x][0] if y!=base and mapto[y]!=name})
        names[name]=deps;write(name,deps,'\n'.join(mods[x][1] for x in g))
    write(out,[mapto[root]],mods[out][1]);names[out]=[mapto[root]]
    (O/spec.get('manifest','raw48-c1lb-groups.json')).write_text(json.dumps(names,indent=2)+'\n')
    print(stats,count,len(groups),flush=True)
if __name__=='__main__':main()
