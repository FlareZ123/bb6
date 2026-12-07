#!/usr/bin/env python3
"""Replay 14 observed Raw134 late first queries with packed, kernel-checked edges.

Every integer checkpoint is merely an untrusted hint. The existing Agent13
PackedZipper correspondence transports the exact concatenated run to knownRun;
the last-hole certificate then bounds all compatible completions. No assumption
about a horizon or a sampled trajectory appears in the theorem.
"""
import json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
SPECS=json.loads((HERE/'raw134_deep_late.json').read_text())
BLOCK=2048
BOUND=10000000

def trace(code,n,slot):
    tab=[None if x=='---' else (int(x[0]),x[1]=='R',ord(x[2])-65) for x in (code[i:i+3] for i in range(0,36,3))]
    assert tab.count(None)==1 and tab[slot] is None
    q=l=r=0
    cp=[(0,q,l,r)]
    for i in range(n):
        v=tab[2*q+(l&1)]
        assert v is not None,(code,i)
        w,right,q=v
        if right:l,r=((l>>1)<<2)|(w<<1)|(r&1),r>>1
        else:l,r=l>>1,(r<<1)|w
        if (i+1)%BLOCK==0 or i+1==n:cp.append((i+1,q,l,r))
    assert 2*q+(l&1)==slot
    return tab,cp

def emit(out,name,code,n,slot):
    table,cp=trace(code,n,slot)
    module='Raw134'+name
    namespace='BB6Generated.'+module
    p=['import PackedZipper','import ZipThreeHoleAudit','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
       'namespace '+namespace,
       'open BB6Coverage BB6Coverage.Agent13PackedZipper BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent8TNFPath BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit',
       'def sourceTable : PartialMachine']
    for ix,t in enumerate(table):
        if t is not None:
            w,right,q=t
            p.append(f'  | ({ix//2},{str(bool(ix%2)).lower()}) => some (some ⟨{str(bool(w)).lower()},{str(right).lower()},{q}⟩)')
    p+=['  | _ => none','def s0 : P := startP']
    for i,(_,q,l,r) in enumerate(cp[1:],1):
        p.append(f'def s{i} : P := ⟨{q}, {hex(l)}, {hex(r)}⟩')
    for i in range(len(cp)-1):
        k=cp[i+1][0]-cp[i][0]
        p.append(f'theorem edge{i} : runP sourceTable {k} s{i} = some s{i+1} := by decide +kernel')
    end=len(cp)-1
    def joins(i,j):
        if j==i+1:return f'edge{i}'
        m=(i+j)//2
        a,b=joins(i,m),joins(m,j)
        k=cp[m][0]-cp[i][0];h=cp[j][0]-cp[m][0]
        ident=f'join_{i}_{j}'
        p.append(f'theorem {ident} : runP sourceTable {k+h} s{i} = some s{j} := @joinP sourceTable {k} {h} s{i} s{m} s{j} {a} {b}')
        return ident
    full=joins(0,end)
    hole=f'({slot//2},{str(bool(slot%2)).lower()})'
    p += [f'theorem query : runP sourceTable {n} startP = some s{end} := {full}',
          f'theorem packed_read : readRunP sourceTable {n} = some {hole} := by',
          '  unfold readRunP',
          '  rw [query]',
          '  rfl',
          f'theorem checked : zipCheck {BOUND} sourceTable (.last {n} {hole}) = true := by',
          f'  have h : zipRead sourceTable {n} = some {hole} := (readRunP_eq sourceTable {n}).symm.trans packed_read',
          '  simp only [zipCheck,zipQueryOK,h]',
          '  decide',
          f'theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound {BOUND} m := by',
          f'  have hv : zipQueryOK {BOUND} sourceTable {n} {hole} = true ∧ restOK sourceTable {hole} = true := by',
          '    simpa only [zipCheck,Bool.and_eq_true] using checked',
          '  obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hv.1',
          f'  cases hr : knownRun sourceTable {n} with',
          '  | none => simp [hr] at hread',
          '  | some c =>',
          f'    have hs : readSlot c = {hole} := by simpa [hr] using hread',
          f'    have cert : WeightedTNFCertificate {BOUND} sourceTable 6 :=',
          '      .lastHole (by decide) (support6 sourceTable) (by decide) hr',
          '        (by simpa [hs] using hhole)',
          f'        (by simpa [hs] using restOK_sound sourceTable {hole} hv.2)',
          f'        (by simpa [hs] using weightOK_sound sourceTable {hole} {n} {BOUND} hw)',
          '    exact cert.sound m hm',
          '#print axioms safe','end '+namespace]
    (out/(module+'.lean')).write_text('\n'.join(p)+'\n')
    print(module,'steps',n,'edges',end,flush=True)
    return module

def main():
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    selected=SPECS if len(sys.argv)<3 else [r for r in SPECS if r[0] in set(sys.argv[2:])]
    assert selected
    modules=[emit(out,*s) for s in selected]
    (out/'Raw134DeepLateBank.lean').write_text('\n'.join('import '+m for m in modules)+'\n\n'+'\n'.join('#print axioms BB6Generated.'+m+'.safe' for m in modules)+'\n')
if __name__=='__main__':main()
