import Raw134LfLatePrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
open BB6Coverage.Agent1Raw134LdLate BB6Coverage.Agent1Raw134LfLate

namespace BB6Generated.Raw134LfLateChild36
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨true,true,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  @join0 sourceTable 157796 1 (project padded) terminal after
    (@run0_extend Parent4.p sourceTable (c1_extend ⟨true,false,3⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) 157796 (project padded) terminal Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 157797 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild36

