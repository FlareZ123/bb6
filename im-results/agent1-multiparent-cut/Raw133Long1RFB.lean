import Run0LastHole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw133Long1RFB
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
/-- Exact 1034-step blank run to its unique unassigned slot, checked in chunks. -/
def sourceTable : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,1⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,4⟩)
  | (3,true) => some (some ⟨true,true,5⟩)
  | (4,false) => some (some ⟨false,true,3⟩)
  | (4,true) => some (some ⟨true,false,5⟩)
  | (5,false) => some (some ⟨true,false,4⟩)
  | (5,true) => some (some ⟨true,true,0⟩)
  | _ => none
private def c0 : Z0 := ⟨0,[],[]⟩
private def c1 : Z0 := ⟨2,[false,true],[false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true]⟩
private def c2 : Z0 := ⟨1,[true,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true],[true,false,false,true,true,true,true,true,true,true,true]⟩
private def c3 : Z0 := ⟨2,[true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true],[true,true,true,true,true,true,true]⟩
private theorem reach0 : run0 sourceTable 0 ⟨0,[],[]⟩ = some c0 := rfl
private theorem step1 : run0 sourceTable 512 c0 = some c1 := rfl
private theorem reach1 : run0 sourceTable 512 ⟨0,[],[]⟩ = some c1 := join0 reach0 step1
private theorem step2 : run0 sourceTable 512 c1 = some c2 := rfl
private theorem reach2 : run0 sourceTable 1024 ⟨0,[],[]⟩ = some c2 := join0 reach1 step2
private theorem step3 : run0 sourceTable 10 c2 = some c3 := rfl
private theorem reach3 : run0 sourceTable 1034 ⟨0,[],[]⟩ = some c3 := join0 reach2 step3
theorem reached : run0 sourceTable 1034 ⟨0,[],[]⟩ = some c3 := reach3
private theorem rest (s : Slot) (hs : s ≠ (c3.q,c3.l.headD false)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1200 m :=
  BB6.Agent7Run0LastHole.bound sourceTable 1034 1200 c3 reached (by decide) rest (by decide) m hm
#print axioms reached
#print axioms safe
end BB6Generated.Raw133Long1RFB
