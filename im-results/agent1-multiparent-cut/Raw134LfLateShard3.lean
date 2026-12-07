import Raw134LfLatePrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
open BB6Coverage.Agent1Raw134LdLate BB6Coverage.Agent1Raw134LfLate

namespace BB6Generated.Raw134LfLateChild12
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,false,4⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 158185 (project padded) = some after :=
  @join0 sourceTable 158184 1 (project padded) terminal after
    (@run0_extend Parent1.p sourceTable (c1_extend ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) 158184 (project padded) terminal Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 158185 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild12

namespace BB6Generated.Raw134LfLateChild13
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,true,3⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 2 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 2 terminal = some after := by decide
theorem query : run0 sourceTable 158186 (project padded) = some after :=
  @join0 sourceTable 158184 2 (project padded) terminal after
    (@run0_extend Parent1.p sourceTable (c1_extend ⟨true,false,0⟩ ⟨true,true,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) 158184 (project padded) terminal Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 158186 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,true,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild13

namespace BB6Generated.Raw134LfLateChild14
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,true,4⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 158185 (project padded) = some after :=
  @join0 sourceTable 158184 1 (project padded) terminal after
    (@run0_extend Parent1.p sourceTable (c1_extend ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) 158184 (project padded) terminal Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 158185 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild14

namespace BB6Generated.Raw134LfLateChild15
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,false,4⟩) ⟨true,true,0⟩ none ⟨true,false,2⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 184197 (project padded) = some after :=
  @join0 sourceTable 184196 1 (project padded) terminal after
    (@run0_extend Parent2.p sourceTable (c1_extend ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) 184196 (project padded) terminal Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 184197 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild15

namespace BB6Generated.Raw134LfLateChild16
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,1⟩) ⟨true,true,0⟩ none ⟨true,false,2⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 184201 (project padded) = some after :=
  @join0 sourceTable 184196 5 (project padded) terminal after
    (@run0_extend Parent2.p sourceTable (c1_extend ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) 184196 (project padded) terminal Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 184201 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild16

namespace BB6Generated.Raw134LfLateChild17
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,2⟩) ⟨true,true,0⟩ none ⟨true,false,2⟩
def after : Z0 := (run0 sourceTable 12 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 12 terminal = some after := by decide
theorem query : run0 sourceTable 184208 (project padded) = some after :=
  @join0 sourceTable 184196 12 (project padded) terminal after
    (@run0_extend Parent2.p sourceTable (c1_extend ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) 184196 (project padded) terminal Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply @weighted_of_last sourceTable 184208 after query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild17

