import Run0LastHole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw133E0RE1RFFinite0
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
def sourceTable : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,5⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,true,1⟩)
  | (3,false) => some (some ⟨true,false,4⟩)
  | (3,true) => some (some ⟨true,true,0⟩)
  | (4,false) => some (some ⟨false,true,4⟩)
  | (4,true) => some (some ⟨true,true,5⟩)
  | (5,false) => some (some ⟨true,false,1⟩)
  | (5,true) => some (some ⟨false,false,2⟩)
  | _ => none
private def c0 : Z0 := ⟨0,[],[]⟩
private def c1 : Z0 := ⟨1,[true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[true,false,false,true,false,true,false,true,false,true]⟩
private def c2 : Z0 := ⟨5,[true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true]⟩
private def c3 : Z0 := ⟨1,[false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true]⟩
private def c4 : Z0 := ⟨1,[false,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[false]⟩
private def c5 : Z0 := ⟨1,[true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true]⟩
private def c6 : Z0 := ⟨5,[false,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[false,true,false,true]⟩
private def c7 : Z0 := ⟨2,[false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true]⟩
private def c8 : Z0 := ⟨0,[true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true]⟩
private theorem step1 : run0 sourceTable 256 c0 = some c1 := rfl
private theorem step2 : run0 sourceTable 256 c1 = some c2 := rfl
private theorem reach2 : run0 sourceTable 512 ⟨0,[],[]⟩ = some c2 := join0 step1 step2
private theorem step3 : run0 sourceTable 256 c2 = some c3 := rfl
private theorem reach3 : run0 sourceTable 768 ⟨0,[],[]⟩ = some c3 := join0 reach2 step3
private theorem step4 : run0 sourceTable 256 c3 = some c4 := rfl
private theorem reach4 : run0 sourceTable 1024 ⟨0,[],[]⟩ = some c4 := join0 reach3 step4
private theorem step5 : run0 sourceTable 256 c4 = some c5 := rfl
private theorem reach5 : run0 sourceTable 1280 ⟨0,[],[]⟩ = some c5 := join0 reach4 step5
private theorem step6 : run0 sourceTable 256 c5 = some c6 := rfl
private theorem reach6 : run0 sourceTable 1536 ⟨0,[],[]⟩ = some c6 := join0 reach5 step6
private theorem step7 : run0 sourceTable 256 c6 = some c7 := rfl
private theorem reach7 : run0 sourceTable 1792 ⟨0,[],[]⟩ = some c7 := join0 reach6 step7
private theorem step8 : run0 sourceTable 2 c7 = some c8 := rfl
private theorem reach8 : run0 sourceTable 1794 ⟨0,[],[]⟩ = some c8 := join0 reach7 step8
theorem reached : run0 sourceTable 1794 ⟨0,[],[]⟩ = some c8 := reach8
private theorem rest (s : Slot) (hs : s ≠ (c8.q,c8.l.headD false)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 5000 m :=
  BB6.Agent7Run0LastHole.bound sourceTable 1794 5000 c8 reached (by decide) rest (by decide) m hm
#print axioms reached
#print axioms safe
end BB6Generated.Raw133E0RE1RFFinite0
