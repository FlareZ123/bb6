from pathlib import Path
import json
rows=list(map(json.loads,Path('quad.jsonl').read_text().splitlines()))
for id in (177,178,180,181):
    ns=f'BB6.Agent8Raw54.Returns.Case{id}'
    recs=[r for r in rows if r['id']==({178:177,181:180}.get(id,id))]
    s=f'''import Raw54Return{id}Macros
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.SymbolicSweep BB6.Agent13BlankDelay BB6.Agent8Raw54.Returns

def B (k c : Nat) : Z0 := ⟨1,[false,true],List.replicate (5*k+c) true⟩
theorem shift (k c : Nat) : B k (c+5) = B (k+1) c := by
  unfold B
  rw [show 5*k+(c+5)=5*(k+1)+c by omega]
'''
    for r in recs:
        c=r['c'];d=c+r['inc'];base=r['base'];slope=r['slope']
        s+=f'''theorem b{c} (k : Nat) : run0 p ({base}+{slope}*k) (B k {c}) = some (B k {d}) := by
  have h := m{c}Run k [] []
  change run0 p ({base}+{slope}*k) ⟨1,[false,true],rep (List.replicate 5 true) k ++ List.replicate {c} true⟩ = some ⟨1,[false,true],rep (List.replicate 5 true) k ++ List.replicate {d} true⟩ at h
  simpa only [rep_replicate,List.replicate_append_replicate,B] using h
'''
    slope=recs[0]['slope'];base=sum(r['base'] for r in recs)+4*slope
    s+=f'''def family (k : Nat) : Z0 := B (3*k) 3

theorem first : run0 p 10 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel

theorem growth (k : Nat) : run0 p ({base}+{4*slope*3}*k) (family k) = some (family (k+1)) := by
  have h3 := b3 (3*k)
  have h4 := b4 (3*k+1)
  have h6 := b6 (3*k+1)
  have h5 := b5 (3*k+2)
  rw [show B (3*k) 9 = B (3*k+1) 4 from shift (3*k) 4] at h3
  rw [show B (3*k+1) 10 = B (3*k+2) 5 by simpa only [Nat.add_assoc] using shift (3*k+1) 5] at h6
  rw [show B (3*k+2) 8 = B (3*(k+1)) 3 by rw [shift (3*k+2) 3]; congr 1] at h5
  have h := join0 (join0 (join0 h3 h4) h6) h5
  unfold family
  rw [show {base}+{4*slope*3}*k = ({recs[0]["base"]}+{slope}*(3*k))+({recs[1]["base"]}+{slope}*(3*k+1))+({recs[3]["base"]}+{slope}*(3*k+1))+({recs[2]["base"]}+{slope}*(3*k+2)) by omega]
  exact h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 10 (fun k => {base}+{4*slope*3}*k) first (by intro k; omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end {ns}
'''
    (Path('macro')/f'Raw54Return{id}.lean').write_text(s)
