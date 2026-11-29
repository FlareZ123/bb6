"""Recreate independently checked D110 E0 child subtrees at B=5000.

Inputs: --inputs directory containing extracted GitHub artifacts in
subdirectories named by artifact ID; --out directory holding the pinned
original Lean source/object closure.  Emits a topological compile list.
The certificate producer is untrusted: each subtree check is proved in Lean.
"""
import argparse, gzip, json, base64, lzma, hashlib, sys
from pathlib import Path
from generate_direct10_multi import (
    MOVES, parse, raw, refine, slot, move, farterm, generate, generate_pumps
)

HERE=Path(__file__).resolve().parent
STEM='Raw36D110'
NS='BB6.Agent29'+STEM
HEAD=f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight BB6.Agent29Raw36
open BB6.Agent19CanonicalPartial
'''
END=f'\nend {NS}\n'

def load(root):
    got=json.load(gzip.open(root/'15254239246/direct10.json.gz'))
    keys=sorted(k.replace('_','') for k in got['opens'])
    assert len(keys)==len(set(keys))==2638
    far={t.replace('_',''):['f',v] for t,v in (line.split() for line in (root/'15266667082/found.tsv').read_text().splitlines())}
    struct={t.replace('_',''):v for t,v in json.loads((root/'15266524122/structured.json').read_text())}
    assert len(far)==1705 and len(struct)==809 and not set(far)&set(struct)
    evidence=far|struct
    hard='1RB---1RC1LC0RD1RF0LD0RE1LB1RA1RE0LF'
    assert hard not in evidence
    evidence[hard]=['r',6,9,5,1318]
    for name in ('15266979651/a29-d110-0lf-five-search.json','15273123934/a29-d110-0RF-search.json'):
        for x in json.loads((root/name).read_text())['results']:
            t=x['table'].replace('_','');assert t in keys and t not in evidence
            if 'params' in x:evidence[t]=x['params']+[x['reachable']]
            else:
                assert t=='1RB0LA1RC---0RD0LA0LD0RE0RF1RA1LF1LC'
                evidence[t]=['h','Raw36D110Hard11','BB6.Agent29Raw36D110Hard11']
    evidence['1RB0LA1RC---0RD1RF0LD0RE0RF1RC1LF1RA']=['l',2634,3]
    bank=lzma.decompress(base64.b64decode((HERE/'d110-later-bank.json.xz.b64').read_text()))
    assert hashlib.sha256(bank).hexdigest()=='66f5dcb7bf8f71ca12f467c136d421ffabf6d6b660f8b9cb77a49e9e9432ece7'
    for more in (dict(json.loads(bank)),dict(json.loads((HERE/'d110-later-extra.json').read_text()))):
        assert not set(more)&set(evidence);evidence.update(more)
    evidence['1RB0LF1RC1RD0RD0RA0LD0RE1RF---1LA0LC']=['h','Raw36D110SweepHard6','BB6.Agent29Raw36D110SweepHard6']
    assert set(evidence)<=set(keys)
    print('OPEN missing:',set(keys)-set(evidence),flush=True)
    return got,evidence

def generate_child(root,out,index,B=5000,small=300,shard=3000):
    got,evidence=load(root);P=parse(got['parent']);cut=got['cut']
    tag,n,s,kids=got['tree'];assert tag=='split' and s==8 and n==6
    t=kids[index];mv=MOVES[index];prefix=STEM+f'C{index:02d}';nm=f'kid{index:02d}'
    def subtree_keys(t):
        if t[0]=='open':return {t[1].replace('_','')}
        if t[0]=='split':return set().union(*(subtree_keys(v) for v in t[3]))
        return set()
    keys=sorted(subtree_keys(t))
    assert all(k in evidence for k in keys),[k for k in keys if k not in evidence]
    rows=[(k,evidence[k]) for k in keys]
    external=generate([(k,v) for k,v in rows if v[0] not in ('h','l','g')],out,prefix,'BB6.Agent29'+prefix+'Automata')
    external.update(generate_pumps(rows,out,prefix,'BB6.Agent29'+prefix+'Pump'))
    manual=sorted({v[1] for _,v in rows if v[0]=='h'})
    for mod in manual:
        if mod=='Raw36D110Hard11':
            (out/(mod+'.lean')).write_bytes((HERE/(mod+'.lean')).read_bytes())
        elif mod=='Raw36D110SweepHard6':
            source=lzma.decompress(base64.b64decode((HERE/(mod+'.lean.xz.b64')).read_text()))
            assert hashlib.sha256(source).hexdigest()=='f9fe96dd077d6aeed1debc5dcba25b7d65e0bbc525a25763caaeec9e1ceafd35'
            (out/(mod+'.lean')).write_bytes(source)
        else:raise ValueError(mod)
    base=f'''abbrev b1 : PartialMachine := refine BB6.Agent29Raw36.parent (3,true) (some {move(MOVES[10])})
abbrev b1Child (mv : Move) : PartialMachine := refine b1 {slot(s)} (some mv)
theorem b1_root : b1 initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem b1_nohalt : weightedTNFNoAssignedHalt b1 :=
  weightedTNFNoAssignedHalt_refine _ _ _ parent_nohalt
theorem b1_support : TNFSupport b1 {cut} := supportOK_sound _ _ (by decide)
theorem b1Child_root (mv : Move) : b1Child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne b1 {slot(s)} (some mv) (by decide) b1_root
theorem b1Child_nohalt (mv : Move) : weightedTNFNoAssignedHalt (b1Child mv) :=
  weightedTNFNoAssignedHalt_refine _ _ _ b1_nohalt
'''
    (out/(STEM+'Base.lean')).write_text('import CanonicalPrefixFast\nimport Raw36Cut\n'+HEAD+base+END)
    used=set();sizes={};counter=0;mods=[]
    def size(t):
        if id(t) not in sizes:sizes[id(t)]=1+sum(map(size,t[3])) if t[0]=='split' else 1
        return sizes[id(t)]
    def render(p,c,t,imports):
        tag,*x=t
        if tag=='cycle':e,k,r,b=x;return f'.cycle {e} {k} {str(r).lower()} ({b})'
        if tag=='last':n,s=x;return f'.last {n} {slot(s)}'
        if tag=='far':return farterm(p,x[0])
        if tag=='open':
            k=raw(p);assert p==parse(x[0]) and k not in used
            used.add(k);v=evidence[k]
            if v[0]=='f':return farterm(p,v[1])
            if v[0]=='l':return f'.last {v[1]} {slot(v[2])}'
            mod,ns=v[1:] if v[0]=='h' else external[k]
            imports.add(mod);return f'.proven {ns}.table {ns}.never'
        assert tag=='split';n,s,kids=x;assert len(kids)==24 and p[s]=='---' and s//2<c
        return f'.split {n} {slot(s)} (byMove [\n'+',\n'.join(render(refine(p,s,mv),max(c,j%6+1),k,imports) if j%6<=c else '.last 0 (0,false)' for j,(mv,k) in enumerate(zip(MOVES,kids)))+'])'
    def emit(p,c,t,pexpr,name,body,imports):
        nonlocal counter
        if size(t)<=small:
            body.append(f'def {name} : Audit := {render(p,c,t,imports)}\ntheorem {name}_checked : BB6.Agent29CanonicalFast.check {B} {pexpr} {c} {name} = true := by rw [← BB6.Agent29CanonicalPrefix.prefixCheck_eq]; rfl\n');return
        assert t[0]=='split';_,n,s,kids=t;assert len(kids)==24 and p[s]=='---' and s//2<c
        terms=[];proofs=[]
        for j,(mv,k) in enumerate(zip(MOVES,kids)):
            if j%6>c:
                assert k==['skip'];terms.append('(.last 0 (0,false))');proofs.append('(by rfl)');continue
            pc=f'(refine {pexpr} {slot(s)} (some {move(mv)}))';counter+=1;cn=f'{nm}_part{counter}'
            if size(k)>shard or (size(t)>shard and size(k)>small):
                mod=write_module(refine(p,s,mv),max(c,j%6+1),k,pc,cn);imports.add(mod)
            else:emit(refine(p,s,mv),max(c,j%6+1),k,pc,cn,body,imports)
            terms.append(cn);proofs.append(cn+'_checked')
        xs='['+','.join(terms)+']'
        body.append(f'def {name} : Audit := .split {n} {slot(s)} (byMove {xs})\ntheorem {name}_checked : BB6.Agent29CanonicalFast.check {B} {pexpr} {c} {name} = true :=\n  split24 {B} {pexpr} {c} {n} {slot(s)} {xs} (by rfl)\n    '+'\n    '.join(proofs)+'\n')
    def write_module(p,c,t,pexpr,name,root=False):
        body=[];imports=set();emit(p,c,t,pexpr,name,body,imports)
        mod=f'{STEM}Kid{index:02d}' if root else prefix+'_'+name
        if root:
            body.append(f'theorem {nm}_bound : ∀ m, compatible {pexpr} m → WeightedBound {B} m :=\n  BB6.Agent29CanonicalFast.bound {B} {pexpr} {c} {nm} (by decide) (supportOK_sound _ _ (by decide)) (b1Child_root {mvterm}) (b1Child_nohalt {mvterm}) {nm}_checked\n#print axioms {nm}_bound\n')
        (out/(mod+'.lean')).write_text(f'import {STEM}Base\n'+''.join(f'import {m}\n' for m in sorted(imports))+HEAD+'\n'.join(body)+END)
        mods.append(mod);return mod
    c=max(cut,index%6+1);mvterm=move(mv);pexpr=f'(b1Child {mvterm})'
    write_module(refine(P,s,mv),c,t,pexpr,nm,True)
    assert used==set(keys)
    print('generated',index,'nodes',size(t),'open',len(keys),'modules',len(mods),flush=True)
    producers=sorted(set(mod for mod,ns in external.values()))
    (out/f'compile{index:02d}.txt').write_text('\n'.join([STEM+'Base',*manual,*producers,*mods])+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(__doc__)
    p.add_argument('--inputs',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--child',type=int,required=True)
    p.add_argument('--shard',type=int,default=3000)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    generate_child(a.inputs,a.out,a.child,5000,300,a.shard)
