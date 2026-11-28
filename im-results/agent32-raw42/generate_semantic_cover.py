#!/usr/bin/env python3
"""Generate semantic child Cover adapters and independent exact finite join."""
import re,sys,json
from pathlib import Path
base=Path(sys.argv[1]);branch=sys.argv[2];out=Path(sys.argv[3]);out.mkdir(exist_ok=True);src=base/'gen';prefix='Raw42'+branch+'Closed';root=(src/(prefix+'Root.lean')).read_text();root_base=(src/(prefix+'Base.lean')).read_text();q=re.search(r'theorem qRoot : quickPackedQuery (\d+) pRoot (\d+) \((\d+),(true|false)\)',root);assert q,q
B,n,slot,a=q.groups();cut=int(re.search(r'theorem cRoot : closedCheck \d+ (\d+) pRoot',root)[1]);p=re.search(r'abbrev p := (.+)',root_base)[1];s=f'({slot},{a})';ns='BB6.Agent32Raw42'+branch+'.Closed';ns2='BB6.Agent32Raw42'+branch+'.Semantic';opens='open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath\nopen BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit\nopen BB6.Agent32PartialCut BB6.Agent32PackedClosed BB6.Agent32Raw59QuickWeight\n';head='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
bs=lambda b:'true' if b else 'false'
args={}
for w in (0,1):
 for r in (0,1):
  for j in range(min(cut,5)+1):
   k=f'{12*w+6*r+j:02d}';m=prefix+'Root_'+k;actual=m if (src/(m+'.lean')).exists() else prefix+'RootSmall';text=(src/(actual+'.lean')).read_text();subcut=int(re.search(r'theorem cRoot_'+k+r' : closedCheck '+B+r' (\d+) pRoot_'+k,text)[1]);assert subcut==cut+(j==cut)
   mv=f'⟨{bs(w)},{bs(r)},{j}⟩';typ=f'Cover (WeightedBound {B}) (refine ({p}) {s} (some {mv}))';args[k]=typ
   decl=f'''import {actual}
{head}namespace {ns2}
{opens}open {ns}

theorem cover_{k} : {typ} := by
  have hs : TNFSupport pRoot_{k} {subcut} := by
    intro s t h
    rcases s with ⟨q,b⟩
    have hv : ∀ q : Fin 6, ∀ b : Bool, ∀ t : Transition,
        pRoot_{k} (q,b) = some t → q.val < {subcut} ∧
        ∀ mv, t = some mv → mv.next.val < {subcut} := by decide
    exact hv q b t h
  exact closedCover {B} {subcut} pRoot_{k} tRoot_{k} (by decide) hs (by decide)
    (weightedTNFNoAssignedHalt_refine _ _ _ (weightedTNFNoAssignedHalt_refine _ _ _ BB6.Agent32Raw42.parent_nohalt)) cRoot_{k}
#print axioms cover_{k}
end {ns2}
''';(out/(f'Raw42{branch}Semantic_{k}.lean')).write_text(decl)
join=f'''import Raw42SemanticJoin
import {prefix}Base
{head}namespace {ns2}
{opens}

theorem cover_from_named
'''+''.join(f'    (h{k} : {v})\n' for k,v in sorted(args.items()))+f'''    : Cover (WeightedBound {B}) ({p}) := by
  have hs : TNFSupport ({p}) {cut} := by
    intro s t h
    rcases s with ⟨q,b⟩
    have hv : ∀ q : Fin 6, ∀ b : Bool, ∀ t : Transition,
        ({p}) (q,b) = some t → q.val < {cut} ∧
        ∀ mv, t = some mv → mv.next.val < {cut} := by decide
    exact hv q b t h
  apply BB6.Agent32SemanticJoin.cover_from_children {B} {cut} ({p}) {n} {s} (by decide) hs (by decide) (by decide)
  intro mv hm
  rcases mv with ⟨w,r,q⟩
  have hq : '''+' ∨ '.join(f'q = {i}' for i in range(min(cut,5)+1))+''' := by omega
  rcases hq with '''+'|'.join(['rfl']*(min(cut,5)+1))+'''
  all_goals cases w <;> cases r
'''+''.join(f'  · exact h{12*w+6*r+j:02d}\n' for j in range(min(cut,5)+1) for w in (0,1) for r in (0,1))+f'#print axioms cover_from_named\nend {ns2}\n';(out/f'Raw42{branch}SemanticJoin.lean').write_text(join)
(out/f'{branch}-claims.json').write_text(json.dumps({'branch':branch,'bound':int(B),'parent':p,'query':[int(n),s],'cut':cut,'child_types':args,'join':ns2+'.cover_from_named'},indent=2)+'\n');print(branch,len(args),'semantic child adapters and one conditional join')
