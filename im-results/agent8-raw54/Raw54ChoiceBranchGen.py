#!/usr/bin/env python3
"""Emit adaptive independent kernel cuts with a shared envelope bank.
Usage: Raw54ChoiceBranchGen.py tree.json Raw54OneRDBank.lean PATH OUT [max_nodes] [greedy_dim]
PATH is ordinary move-code indices separated by commas.
"""
import ast,re,sys
from pathlib import Path
from Raw54OneRDFARBankGen import partial
from Raw54ChoiceCutGen import load_cut,make_envs
COMMON='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
OPEN='open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot\nopen BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.OneRDBankAudit BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.FARQuick BB6.Agent8Raw54.FARSparse BB6.Agent8Raw54.ChoiceAudit\n'
NS='BB6.Agent8Raw54.ChoiceBranches'
ORDER=[12*w+6*r+q for q in range(6) for w in range(2) for r in range(2)]
def name(path): return 'Raw54ChoiceBranch'+'_'.join(f'{x:02d}' for x in path)
def rows(r): return [[j for j in range(x.bit_length()) if (x>>j)&1] for x in r]
def size(t): return 1+sum(map(size,t[3])) if t[0]=='split' else 1
def parent_facts(p):
    return [f'def p : PartialMachine := {partial(p)}\n','theorem hf : p initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel\n','theorem hno : weightedTNFNoAssignedHalt p := by\n  intro s\n  rcases s with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel\n']

def emit(tree_path,bank_path,path,out,limit=2500,greedy_dim=7):
    bank=[(r=='true',int(d),ast.literal_eval(a)) for r,d,a in re.findall(r'⟨(true|false),(\d+),by decide,(\[.*?\])⟩',bank_path.read_text())]
    t,p=load_cut(tree_path,path); envs,mapping,_=make_envs(t,p,bank,greedy_limit=greedy_dim)
    print('TOTAL',len(mapping),len(envs),flush=True)
    out.mkdir(parents=True,exist_ok=True); base=name(path); env_part={}; parts=[]; chunk=[]; weight=0
    for i,env in enumerate(envs):
        w=env[1]*sum(x.bit_count() for x in env[6])
        if chunk and (weight+w>1250 or len(chunk)>=32): parts.append(chunk); chunk=[]; weight=0
        chunk.append(i); weight+=w
    if chunk: parts.append(chunk)
    for j,ids in enumerate(parts):
        mod=base+f'Env{j:03d}'; ns=f'{NS}.{mod}'
        lines=['import Raw54FARSparse\n',COMMON,f'namespace {ns}\n',OPEN.replace(' BB6.Agent8Raw54.ChoiceAudit','')]
        for i in ids:
            rev,d,raw,r0,r1,z,used,n=envs[i]; env_part[i]=mod
            lines += [f'-- {n} original FAR leaves\ndef env{i} : Envelope := ⟨{str(rev).lower()},{d},⟨0,{raw},{r0},{r1},{z}⟩,{used}⟩\n',f'def rows{i} : SparseRows := ⟨{rows(r0)},{rows(r1)}⟩\n',f'theorem chk{i} : env{i}.check = true := sparseEnvelopeCheck_sound env{i} rows{i} (by decide +kernel)\n']
        lines += [f'#print axioms chk{ids[-1]}\nend {ns}\n']
        (out/(mod+'.lean')).write_text(''.join(lines))

    def subcut(t,p,path):
        mod=name(path); ns=f'{NS}.{mod}'
        if size(t)>limit:
            assert t[0]=='split'; s=t[2]
            kids=[subcut(k,p[:s]+[v]+p[s+1:],path+[v]) for v,k in enumerate(t[3])]
            lines=['import Raw54ChoiceAudit\n',''.join(f'import {kid}\n' for kid,_ in kids),COMMON,f'namespace {ns}\n',OPEN.replace(' BB6.Agent8Raw54.FARSparse','')]
            lines+=parent_facts(p); openkids=[kid for kid,n in kids if n]
            if openkids:
                union='('*(len(openkids)-1)+openkids[0]+'.keys'+''.join(' ++ '+k+'.keys)' for k in openkids[1:])
                lines+=[f'def keys : List (List (Option Transition)) := {union}\n']
                for i,k in enumerate(openkids):
                    term='hk' if i==0 else 'Or.inr hk'
                    term='Or.inl ('*(len(openkids)-1-i)+term+')'*(len(openkids)-1-i)
                    lines+=[f'theorem subset{i} (k : List (Option Transition)) (hk : k ∈ {k}.keys) : k ∈ keys := by\n  simp only [keys,List.mem_append]\n  exact {term}\n']
            slot=f'({s//2},{str(bool(s%2)).lower()})'; n=t[1]
            if openkids:
                lines+=[f'theorem coverWith {{B : Nat}} (hB : 1006 ≤ B) (h : CoveredKeys B keys) : Cover (WeightedBound B) p := by\n  apply splitAt (a := 1006) (n := {n}) (s := {slot}) hB hf (by decide +kernel)\n']
            else: lines+=[f'theorem cover : Cover (WeightedBound 1006) p := by\n  apply splitAt (a := 1006) (n := {n}) (s := {slot}) (by decide) hf (by decide +kernel)\n']
            lines+=['  intro mv\n  rcases mv with ⟨w,r,q⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r\n']
            for i in ORDER:
                k,n=kids[i]
                if n: proof=f'({k}.coverWith hB (subsetCovered subset{openkids.index(k)} h))'; bound='(Nat.le_refl B)'
                else: proof=f'{k}.cover'; bound='hB' if openkids else '(Nat.le_refl 1006)'
                lines+=[f'  · exact transportCover {bound} (by decide +kernel) {proof}\n']
            lines+=[f'#print axioms {"coverWith" if openkids else "cover"}\nend {ns}\n']
            (out/(mod+'.lean')).write_text(''.join(lines)); return mod,sum(n for _,n in kids)
        ids=[]; residual=[]
        def collect(t,p):
            if t[0]=='far': ids.append(mapping[(t[1],tuple(p))])
            elif t[0]=='open': residual.append(p)
            elif t[0]=='split':
                s=t[2]
                for v in ORDER: collect(t[3][v],p[:s]+[v]+p[s+1:])
        collect(t,p); ids=sorted(set(ids)); renumber={i:j for j,i in enumerate(ids)}
        deps=sorted({env_part[i] for i in ids})
        def expr(t,p):
            typ=t[0]
            if typ=='far': return f'.far {renumber[mapping[(t[1],tuple(p))]]}'
            if typ=='open': return '.unresolved'
            if typ=='cycle': return f'.cycle {t[1]} {t[2]} {str(t[3]).lower()} ({t[4]})'
            if typ=='last': return f'.last {t[1]} ({t[2]//2},{str(bool(t[2]%2)).lower()})'
            if typ=='split':
                s=t[2]; ks=[expr(k,p[:s]+[v]+p[s+1:]) for v,k in enumerate(t[3])]
                return f'.split {t[1]} ({s//2},{str(bool(s%2)).lower()}) (byBankMove [\n'+',\n'.join(ks)+'\n])'
            raise ValueError(t)
        lines=['import Raw54ChoiceAudit\nimport Raw54FARSparse\n',''.join(f'import {x}\n' for x in deps),COMMON,f'namespace {ns}\n',OPEN]
        lines+=['def entries : List Envelope := ['+','.join(f'{env_part[i]}.env{i}' for i in ids)+']\n','theorem checked : entries.all Envelope.check = true := by\n  simp only [entries,List.all_cons,List.all_nil'+''.join(f',{env_part[i]}.chk{i}' for i in ids)+',Bool.true_and]\n','def bank : Array Envelope := entries.toArray\n','theorem hb : verified bank := verified_of_all bank (by simpa [bank] using checked)\n']
        lines+=parent_facts(p)+[f'def tree : BankAudit := {expr(t,p)}\n','theorem hc : BB6.Agent8Raw54.ChoiceAudit.prefixCheck bank 1006 p tree = true := by decide +kernel\n']
        if residual:
            lines+=['def keys : List (List (Option Transition)) := ['+','.join('key ('+partial(k)+')' for k in residual)+']\n','theorem residual_eq : residualKeys p tree = keys := by decide +kernel\n','theorem coverWith {B : Nat} (hB : 1006 ≤ B) (h : CoveredKeys B keys) : Cover (WeightedBound B) p :=\n  BB6.Agent8Raw54.ChoiceAudit.close hB hb hf hno hc (by rw [residual_eq]; intro k hk; exact hk) h\n','#print axioms coverWith\n']
        else: lines+=['theorem empty : residualKeys p tree = [] := by decide +kernel\n','theorem cover : Cover (WeightedBound 1006) p := BB6.Agent8Raw54.ChoiceAudit.close (by decide) hb hf hno hc (by rw [empty]; simp) (emptyCovered 1006)\n','#print axioms cover\n']
        lines+=[f'end {ns}\n']; (out/(mod+'.lean')).write_text(''.join(lines))
        print('cut',path,'nodes',size(t),'envelopes',len(ids),'residual',len(residual),flush=True)
        return mod,len(residual)
    mod,n=subcut(t,p,path)
    closed=mod+'Closed'; ns=f'{NS}.{closed}'
    lines=[f'import {mod}\nimport Raw54ResidualLedger\nimport Raw54SortedSubset\n',COMMON,f'namespace {ns}\n',OPEN,'open BB6.Agent8Raw54.SortedSubset BB6.Agent8Raw54.ResidualLedger\n']
    if n:
        lines+=[f'theorem subset : includedSorted {mod}.keys ResidualLedger.keys = true := by decide +kernel\n',f'theorem cover : Cover (WeightedBound 100000) {mod}.p :=\n  {mod}.coverWith (by decide) (checkedSortedSubset subset ResidualLedger.covered)\n']
    else: lines+=[f'theorem cover : Cover (WeightedBound 100000) {mod}.p := liftCover (by decide) {mod}.cover\n']
    lines+=[f'#print axioms cover\nend {ns}\n']
    (out/(closed+'.lean')).write_text(''.join(lines))
    print('DONE',closed,n,'envelopes',len(envs),'shards',len(parts),flush=True)

if __name__=='__main__':
    emit(Path(sys.argv[1]),Path(sys.argv[2]),[int(x) for x in sys.argv[3].split(',')],Path(sys.argv[4]),int(sys.argv[5]) if len(sys.argv)>5 else 2500,int(sys.argv[6]) if len(sys.argv)>6 else 7)
