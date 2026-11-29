#!/usr/bin/env python3
"""Emit exact canonical-cut source for Raw44 B1=1LC from retained witnesses.

The search and emitter are untrusted. Every branch, witness and state-renaming
quotient is checked by the original Lean kernel. No proof holes are emitted.
"""
import argparse
import gzip
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NS = 'BB6.Agent16Raw44B1LCClosed'
PREFIX = 'Raw44B1LCClosed'
OPEN = '''set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B1LCClosed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent46CanonicalCut BB6.Agent16Raw44Packed
'''
ORDER = [q + offset for q in range(6) for offset in (0, 6, 12, 18)]


def slots(t): return [t.replace('_', '')[j:j+3] for j in range(0, 36, 3)]
def table(p): return '_'.join(''.join(p[j:j+2]) for j in range(0, 12, 2))
def codes(t): return [24 if x == '---' else 4*(ord(x[2])-65)+2*int(x[0])+int(x[1]=='R') for x in slots(t)]
def fmt(i): return f'{int(i>=12)}{"R" if i%12>=6 else "L"}{chr(65+i%6)}'
def move(i): return f'⟨{str(i>=12).lower()},{str(i%12>=6).lower()},{i%6}⟩'
def slot(j): return f'({j//2}, {str(bool(j%2)).lower()})'
def trie(xs):
    if not xs: return '.empty'
    if len(xs)==1 and xs[0]==0: return '.leaf'
    return f'(.branch {trie([x//2 for x in xs if x%2==0])} {trie([x//2 for x in xs if x%2==1])})'
def mask(xs): return hex(sum(x << (2*i) for i,x in enumerate(xs)))


def ngram_src(name,t,k,edges,ids):
    K=2**k; rows=[[] for _ in range(12)]
    for a in ids: rows[a//(K*K)].append(a%(K*K))
    return f'''namespace {name}
open BB6Coverage BB6.Agent1NGram
def table : PartialMachine := FAR.fromCodes {codes(t)}
def cert : Cert := ⟨{k-1}, {mask(edges[0])}, {mask(edges[1])}, #[{', '.join(map(trie,rows))}]⟩
theorem checked : check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent1NGram.never table cert checked m hm
end {name}
'''


def far_src(i,t,rev,dfa):
    p=codes(t);d=len(dfa)//2;N=6*d+1;H=N-1;halt=1<<H;rows=[0]*(2*N);rows[H]=rows[N+H]=halt;rules=[]
    for l in range(d):
        for q in range(6):
            for a in range(2):
                x=p[2*q+a];dst=a*N+6*l+q
                if x==24: rows[dst]=halt; continue
                w=x//2%2;n=x//4
                if (x%2)^rev: rows[dst]=1<<(6*dfa[2*l+w]+n)
                else: rules.extend((dst,b*N+6*j+n,w*N) for j in range(d) for b in range(2) if dfa[2*j+b]==l)
    while True:
        z=halt
        while True:
            z1=z
            for j in range(N):
                if rows[j]&z: z|=1<<j
            if z==z1: break
        if z&1: raise ValueError(f'unsafe witness {i}')
        changed=False
        for dst,src,off in rules:
            x=rows[dst];m=rows[src]
            while m:
                bit=m&-m;m-=bit;x|=rows[off+bit.bit_length()-1]
            if x!=rows[dst]: rows[dst]=x;changed=True
        if not changed: break
    rhs='(reflectPartial table)' if rev else 'table'
    proof='reflectNever m (C.sound (reflectPartial table) (C.fastValid_sound _ checked) (reflectTable m) (reflectCompatible table m hm))' if rev else 'C.sound table (C.fastValid_sound _ checked) m hm'
    return f'''namespace Leaf{i}
-- {t}
def table : PartialMachine := fromCodes {p}
def C : Data {d} := ⟨0, {dfa}, {rows[:N]}, {rows[N:]}, {z}⟩
theorem checked : C.fastValid {rhs} = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := {proof}
#print axioms never
end Leaf{i}
'''


def main():
    global NS, PREFIX, OPEN
    ap=argparse.ArgumentParser();ap.add_argument('output',type=Path);ap.add_argument('--b1',default='1LC');ap.add_argument('--c1');ap.add_argument('--witnesses',type=Path);ap.add_argument('--tree',type=Path);ap.add_argument('--threshold',type=int,default=145);ap.add_argument('--module-nodes',type=int,default=3000);ap.add_argument('--pump-emitter',type=Path,default=HERE.parent/'agent19-raw40-cut'/'emit_autopump.py');ap.add_argument('--ngram-group-size',type=int,default=32);ap.add_argument('--ngram-max-bytes',type=int,default=0);ap.add_argument('--allow-unresolved',action='store_true',help='emit checked frontier, not a complete Cover, with explicit witness miss roster');a=ap.parse_args()
    if a.ngram_group_size < 1 or a.ngram_max_bytes < 0: ap.error('invalid ngram module limits')
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    options={'b1':a.b1}
    if a.c1: options['c1']=a.c1
    stem=('Raw44B1LC' if a.b1=='1LC' else 'Raw44B1'+a.b1)+('C1'+a.c1 if a.c1 else '')
    PREFIX=stem+'Closed'; NS='BB6.Agent16'+PREFIX
    OPEN=OPEN.replace('BB6.Agent16Raw44B1LCClosed',NS)
    data=json.loads(a.tree.read_text() if a.tree else subprocess.check_output(['node',str(HERE/'canonical_search.cjs'),json.dumps(options)]))
    root='1RB---_1RC'+a.b1+'_0RD'+(a.c1 or '---')+'_1LD1LB_------_------'
    assert data['root']==root and not data['boundary'] and not data['stats']['known']
    wpath=a.witnesses or (HERE/'1LC-closed-witnesses.json.gz' if (a.b1,a.c1)==('1LC',None) else None)
    W=json.loads(gzip.decompress(wpath.read_bytes()) if wpath.suffix=='.gz' else wpath.read_text()) if wpath else dict(pump=[],far=[],deep=[],counter=[],cycle=[])
    fixed={};B=max([data['stats']['maxQuery']]+[r[2] for r in W.get('last',[])])+6
    def write(name,imports,body,opened=True):
        if a.allow_unresolved:
            # A partial cut must never claim closedCut. Strip only the generated
            # closedness declarations, retaining each independent check proof.
            body=re.sub(r'^theorem cut[^\n]*_each_closed\b[\s\S]*?(?=^theorem |\Z)', '', body, flags=re.M)
            body=re.sub(r'^theorem cut[^\n]*_closed\b[\s\S]*?(?=^(?:def |theorem )|\Z)', '', body, flags=re.M)
        (out/(name+'.lean')).write_text(''.join(f'import {m}\n' for m in sorted(set(imports)))+(OPEN if opened else '')+body+(f'\nend {NS}\n' if opened else ''))
    # Compact exact witness data, checked by the same kernel as ordinary leaves.
    for j in range(0,len(W['pump']),16):
        rows=W['pump'][j:j+16];mod=f'{stem}Pump{j//16:02}';tmp=out/(mod+'.jsonl');tmp.write_text(''.join(json.dumps(row)+'\n' for row in rows))
        (out/(mod+'.lean')).write_text(subprocess.check_output([sys.executable,str(a.pump_emitter),str(tmp),'BB6.Agent16'+stem+'Pump'],text=True));tmp.unlink()
        for i,t,*_ in rows: fixed[t]=(mod,f'BB6.Agent16{stem}Pump.Leaf{i}.table',f'BB6.Agent16{stem}Pump.Leaf{i}.never')
    mod=stem+'FARDirect';write(mod,['FastFAR'],'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent16'+stem+'FAR\nopen BB6Coverage BB6Coverage.FAR\n'+''.join(far_src(*r) for r in W['far'])+'end BB6.Agent16'+stem+'FAR\n',False)
    for i,t,*_ in W['far']: fixed[t]=(mod,f'BB6.Agent16{stem}FAR.Leaf{i}.table',f'BB6.Agent16{stem}FAR.Leaf{i}.never')
    for i,t,k in W['deep']:
        r=json.loads(subprocess.check_output(['node','-e','const s=require(process.argv[1]); const p=process.argv[2].replaceAll("_","").match(/.../g).map(s.enc); console.log(JSON.stringify(s.ngram(p,Number(process.argv[3]),2000000)))',str(HERE/'canonical_search.cjs'),t,str(k)]));assert r['ok']
        mod=stem+'Deep'+str(i);name=NS+'.Deep'+str(i);write(mod,['NGramCertificate','FARCheck'],'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+ngram_src(name,t,k,r['edges'],r['ids']),False);fixed[t]=(mod,name+'.table',name+'.never')
    for i,t,p,n in W['counter']:fixed[t]=('Raw44B1LC96Counter',p,n)
    for i,t,mod,p,n in W.get('external',[]):fixed[t]=(mod,p,n)
    cycles={t:f'.closed (.cycle {e} {k} {str(r).lower()} ({b}))' for _,t,e,k,r,b in W['cycle']}
    lasts={t:f'.closed (.last {n} {slot(j)})' for _,t,n,j in W.get('last',[])}
    witnessed=set(fixed)|set(cycles)|set(lasts)
    roster={t[0] for t in data['hard']}
    missing=roster-witnessed
    assert witnessed <= roster
    if a.allow_unresolved:
        assert missing == {row[1] for row in W['miss']}, 'explicit remaining roster mismatch'
    else:
        assert not missing, 'complete cover requested with unresolved leaves'
    root=data['root'];p0=slots(root);cut0=data['cut'];base=PREFIX+'Base'
    support=[]
    for j,x in enumerate(p0):
        rhs='none' if x=='---' else f'some (some ⟨{str(x[0]=="1").lower()},{str(x[1]=="R").lower()},{ord(x[2])-65}⟩)'
        support.append(f'  · have ht : parent {slot(j)} = {rhs} := by decide +kernel\n    rw [ht] at h\n    cases h\n')
        if x!='---':support.append('    constructor\n    · decide\n    · intro mv he; cases he; decide\n')
    write(base,['PackedFastCheck','Agent46CompleteCut','WeightedTNF'],f'''def parent : PartialMachine := FAR.fromCodes {codes(root)}
def bound : Nat := {B}
def initialCut : Nat := {cut0}
theorem root_ok : parent initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel
theorem nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel
theorem support : TNFSupport parent initialCut := by
  intro s t h
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
'''+''.join(support))
    sizes={}
    def count(t):
        sizes[id(t)]=1+sum(count(x) for x in t[3]) if t[0]=='b' else 1
        return sizes[id(t)]
    count(data['tree']); modules=[]
    def emit_module(t,p,c,p_expr,label,force_join=False):
        name=PREFIX+'Part'+label;imports={base};body=[];ng=[]
        def descend(t,p,c,p_expr,label):
            kind=t[0]
            if kind!='b':
                tab=table(p)
                if kind=='c':return f'.closed (.cycle {t[1]} {t[2]} {str(t[3]).lower()} ({t[4]}))'
                if kind=='l':return f'.closed (.last {t[1]} {slot(t[2])})'
                if kind=='s':return f'.state {t[1]}'
                if kind=='n':
                    assert t[1]==tab;tag=f'{NS}.NG{label}';ng.append(ngram_src(tag,*t[1:]));return f'.closed (.proven {tag}.table {tag}.never)'
                if kind=='u' and tab in cycles:return cycles[tab]
                if kind=='u' and tab in lasts:return lasts[tab]
                if kind=='u' and tab in fixed:
                    mod,pf,nf=fixed[tab];imports.add(mod);return f'.closed (.proven {pf} {nf})'
                if kind=='u' and a.allow_unresolved and tab in missing:return '.unresolved'
                raise ValueError((tab,t))
            _,n,j,kids=t;assert p[j]=='---';xs=[]
            for i,ct in enumerate(kids):
                if i%6>c:xs.append('.unresolved');continue
                p2=p.copy();p2[j]=fmt(i);xs.append(descend(ct,p2,max(c,i%6+1),f'(refine {p_expr} {slot(j)} (some {move(i)}))',label+f'_{i:02}'))
            return f'.split {n} {slot(j)} (byCutMove [\n'+',\n'.join(xs)+'\n])'
        def part(t,p,c,p_expr,label,outer=False):
            if not outer and sizes[id(t)]>a.module_nodes:
                imports.add(emit_module(t,p,c,p_expr,label));return
            if sizes[id(t)]<=a.threshold and not (outer and force_join):
                body.append(f'def cut{label} : Cut :=\n{descend(t,p,c,p_expr,label)}\ntheorem cut{label}_checked : Agent46CanonicalCut.check {B} {p_expr} {c} cut{label} = true :=\n  fast_sound (show fast {B} {p_expr} {c} cut{label} = true by decide +kernel)\ntheorem cut{label}_closed : closedCut {c} cut{label} = true := by decide +kernel\n');return
            _,n,j,kids=t;s=slot(j);xs=[]
            for i,ct in enumerate(kids):
                if i%6>c:xs.append('.unresolved');continue
                p2=p.copy();p2[j]=fmt(i);lab=label+f'_{i:02}';xs.append('cut'+lab);part(ct,p2,max(c,i%6+1),f'(refine {p_expr} {s} (some {move(i)}))',lab)
            cases='  rcases mv with ⟨w,r,q⟩\n  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases w <;> cases r\n'
            f='cut'+label
            body.append(f'def {f}_kids : Move → Cut := byCutMove [{",".join(xs)}]\ndef {f} : Cut := .split {n} {s} {f}_kids\ntheorem {f}_each (mv : Move) : (if mv.next.val ≤ {c} then Agent46CanonicalCut.check {B} (refine {p_expr} {s} (some mv)) (nextCut {c} mv) ({f}_kids mv) else true) = true := by\n'+cases+''.join(f'  · {"rfl" if xs[i]==".unresolved" else "exact "+xs[i]+"_checked"}\n' for i in ORDER)+f'theorem {f}_checked : Agent46CanonicalCut.check {B} {p_expr} {c} {f} = true :=\n  split_checked {B} {p_expr} {c} {n} {s} {f}_kids (by decide +kernel) {f}_each\ntheorem {f}_each_closed (mv : Move) : (if mv.next.val ≤ {c} then closedCut (nextCut {c} mv) ({f}_kids mv) else true) = true := by\n'+cases+''.join(f'  · {"rfl" if xs[i]==".unresolved" else "exact "+xs[i]+"_closed"}\n' for i in ORDER)+f'theorem {f}_closed : closedCut {c} {f} = true := by\n  change allMoves (fun mv => if mv.next.val ≤ {c} then closedCut (nextCut {c} mv) ({f}_kids mv) else true) = true\n  exact allMoves_of _ {f}_each_closed\n')
        part(t,p,c,p_expr,label,True)
        # Keep each proof declaration intact; limit per-process n-gram work.
        groups=[];group=[];nbytes=0
        for cert in ng:
            size=len(cert.encode())
            if group and (len(group)>=a.ngram_group_size or
                          (a.ngram_max_bytes and nbytes+size>a.ngram_max_bytes)):
                groups.append(group);group=[];nbytes=0
            group.append(cert);nbytes+=size
        if group: groups.append(group)
        for j,group in enumerate(groups):
            mod=name+'NG'+str(j);write(mod,['NGramCertificate','FARCheck'],'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+''.join(group),False);imports.add(mod)
        write(name,imports,'\n'.join(body));modules.append(name);return name
    top=emit_module(data['tree'],p0,cut0,'parent','Root',data['tree'][0]=='b')
    assembly=f'''theorem frontier (m : Machine) (hm : TNFQuotientCompatible parent m) :
    WeightedBound bound m ∨ ∃ e ∈ residuals parent initialCut cutRoot, TNFQuotientCompatible e.2 m :=
  Agent46CanonicalCut.sound bound parent initialCut cutRoot (by decide) support root_ok nohalt cutRoot_checked m hm

theorem complete (m : Machine) (hm : compatible parent m) : WeightedBound bound m := by
  let e : StatePerm := ⟨id,id,by intro s; rfl,by intro s; rfl⟩
  have hrename : renameTable e m = m := by
    funext s
    rcases s with ⟨q,b⟩
    cases h : m (q,b) with
    | none => simp [renameTable,e,h]
    | some mv => cases mv; simp [renameTable,e,renameMove,h]
  have hq : TNFQuotientCompatible parent m := ⟨e,rfl,by rw [hrename]; exact hm⟩
  rcases frontier m hq with h | ⟨x,hx,_⟩
  · exact h
  · rw [residuals_empty_of_closedCut (p := parent) (cut := initialCut) cutRoot_closed] at hx
    exact False.elim (List.not_mem_nil hx)

theorem cover : Cover (WeightedBound bound) parent := Cover.leaf parent complete
#check cover
#print axioms cover
'''
    if a.allow_unresolved:
        assembly=assembly.split('\ntheorem complete (',1)[0]+'\n#check frontier\n#print axioms frontier\n'
    write(PREFIX+'Assembled',[top],assembly)
    print(json.dumps({'stats':data['stats'],'mass':data['mass'],'bound':B,'modules':len(list(out.glob('*.lean'))),'part_modules':len(modules)}))

if __name__=='__main__':main()
