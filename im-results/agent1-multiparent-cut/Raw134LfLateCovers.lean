import Raw134LfLatePrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
open BB6Coverage.Agent1Raw134LdLate BB6Coverage.Agent1Raw134LfLate

namespace BB6Generated.Raw134LfLate01
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨false,false,2⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨false,false,2⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158184 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨false,false,2⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 8 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate01

namespace BB6Generated.Raw134LfLate02
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨false,false,2⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 12 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨false,false,2⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158572 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨false,false,2⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩ 12 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate02

namespace BB6Generated.Raw134LfLate03
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨false,false,2⟩ (some ⟨true,false,5⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 10 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨false,false,2⟩ (some ⟨true,false,5⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158378 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨false,false,2⟩ (some ⟨true,false,5⟩) ⟨true,true,0⟩ 10 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,5⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate03

namespace BB6Generated.Raw134LfLate04
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,false,3⟩ (some ⟨false,false,1⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,false,3⟩ (some ⟨false,false,1⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 157796 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,false,3⟩ (some ⟨false,false,1⟩) ⟨true,true,0⟩ 4 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨false,false,1⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate04

namespace BB6Generated.Raw134LfLate05
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,true,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,true,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 157990 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,true,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 6 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate05

namespace BB6Generated.Raw134LfLate06
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,true,4⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 10 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,true,4⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158378 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,true,4⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩ 10 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate06

namespace BB6Generated.Raw134LfLate07
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,true,4⟩ (some ⟨true,false,5⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,true,4⟩ (some ⟨true,false,5⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158184 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,true,4⟩ (some ⟨true,false,5⟩) ⟨true,true,0⟩ 8 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate07

namespace BB6Generated.Raw134LfLate08
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ none ⟨true,false,3⟩ (some ⟨false,false,1⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,3⟩ none ⟨true,false,3⟩ (some ⟨false,false,1⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 157796 (project padded) = some terminal :=
  queryLF ⟨true,false,3⟩ ⟨true,false,3⟩ (some ⟨false,false,1⟩) ⟨true,true,0⟩ 4 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,3⟩ ⟨true,false,3⟩ ⟨false,false,1⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate08

namespace BB6Generated.Raw134LfLate09
def sourceTable : PartialMachine := lfTable ⟨true,false,4⟩ none ⟨true,true,0⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,4⟩ none ⟨true,true,0⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 157990 (project padded) = some terminal :=
  queryLF ⟨true,false,4⟩ ⟨true,true,0⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 6 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate09

namespace BB6Generated.Raw134LfLate10
def sourceTable : PartialMachine := lfTable ⟨true,false,4⟩ none ⟨true,false,0⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,4⟩ none ⟨true,false,0⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 157796 (project padded) = some terminal :=
  queryLF ⟨true,false,4⟩ ⟨true,false,0⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 4 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate10

namespace BB6Generated.Raw134LfLate11
def sourceTable : PartialMachine := lfTable ⟨true,false,4⟩ none ⟨false,false,2⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 12 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,4⟩ none ⟨false,false,2⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158572 (project padded) = some terminal :=
  queryLF ⟨true,false,4⟩ ⟨false,false,2⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 12 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,4⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate11

namespace BB6Generated.Raw134LfLate12
def sourceTable : PartialMachine := lfTable ⟨true,false,4⟩ none ⟨true,false,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,4⟩ none ⟨true,false,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158184 (project padded) = some terminal :=
  queryLF ⟨true,false,4⟩ ⟨true,false,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 8 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate12

namespace BB6Generated.Raw134LfLate13
def sourceTable : PartialMachine := lfTable ⟨true,false,4⟩ none ⟨true,true,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
theorem kit : Kit sourceTable 10 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,4⟩ none ⟨true,true,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 158378 (project padded) = some terminal :=
  queryLF ⟨true,false,4⟩ ⟨true,true,4⟩ (some ⟨true,false,0⟩) ⟨true,true,0⟩ 10 10 0 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,4⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate13

namespace BB6Generated.Raw134LfLate14
def sourceTable : PartialMachine := lfTable ⟨true,false,4⟩ none ⟨true,true,0⟩ (some ⟨true,false,0⟩) ⟨true,false,2⟩
theorem kit : Kit sourceTable 6 12 2 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,4⟩ none ⟨true,true,0⟩ (some ⟨true,false,0⟩) ⟨true,false,2⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 sourceTable 184196 (project padded) = some terminal :=
  queryLF ⟨true,false,4⟩ ⟨true,true,0⟩ (some ⟨true,false,0⟩) ⟨true,false,2⟩ 6 12 2 kit
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m :=
  weighted_of_last query (assigned_otherC ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩) (by rfl) (by decide) m hm
#print axioms safe
end BB6Generated.Raw134LfLate14

namespace BB6Generated.Raw134LfLateChild00
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,false,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent0.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild00

namespace BB6Generated.Raw134LfLateChild01
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,1⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 157801 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent0.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild01

namespace BB6Generated.Raw134LfLateChild02
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,2⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 10 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 10 terminal = some after := by decide
theorem query : run0 sourceTable 157806 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent0.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild02

namespace BB6Generated.Raw134LfLateChild03
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent0.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild03

namespace BB6Generated.Raw134LfLateChild04
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,false,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent0.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild04

namespace BB6Generated.Raw134LfLateChild05
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,true,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent0.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild05

namespace BB6Generated.Raw134LfLateChild06
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,false,3⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 2 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 2 terminal = some after := by decide
theorem query : run0 sourceTable 158186 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,false,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,false,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild06

namespace BB6Generated.Raw134LfLateChild07
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,false,4⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 158185 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild07

namespace BB6Generated.Raw134LfLateChild08
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,1⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 158189 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild08

namespace BB6Generated.Raw134LfLateChild09
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,2⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 14 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 14 terminal = some after := by decide
theorem query : run0 sourceTable 158198 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild09

namespace BB6Generated.Raw134LfLateChild10
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,4⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 158185 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild10

namespace BB6Generated.Raw134LfLateChild11
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,false,3⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 2 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 2 terminal = some after := by decide
theorem query : run0 sourceTable 158186 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild11

namespace BB6Generated.Raw134LfLateChild12
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,false,4⟩) ⟨true,false,4⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 158185 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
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
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,true,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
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
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ none) Parent1.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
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
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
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
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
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
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild17

namespace BB6Generated.Raw134LfLateChild18
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,4⟩) ⟨true,true,0⟩ none ⟨true,false,2⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 184197 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild18

namespace BB6Generated.Raw134LfLateChild19
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩ none ⟨true,false,2⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 184197 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild19

namespace BB6Generated.Raw134LfLateChild20
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,true,4⟩) ⟨true,true,0⟩ none ⟨true,false,2⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 184197 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ none) Parent2.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,true,0⟩ ⟨true,false,2⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild20

namespace BB6Generated.Raw134LfLateChild21
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,false,4⟩) ⟨true,true,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157991 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ none) Parent3.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,false,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild21

namespace BB6Generated.Raw134LfLateChild22
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,1⟩) ⟨true,true,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 157995 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ none) Parent3.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,1⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild22

namespace BB6Generated.Raw134LfLateChild23
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,2⟩) ⟨true,true,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 12 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 12 terminal = some after := by decide
theorem query : run0 sourceTable 158002 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ none) Parent3.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,2⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild23

namespace BB6Generated.Raw134LfLateChild24
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨false,true,4⟩) ⟨true,true,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157991 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ none) Parent3.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨false,true,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild24

namespace BB6Generated.Raw134LfLateChild25
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,false,4⟩) ⟨true,true,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157991 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ none) Parent3.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild25

namespace BB6Generated.Raw134LfLateChild26
def sourceTable : PartialMachine := lfTable ⟨true,false,0⟩ (some ⟨true,true,4⟩) ⟨true,true,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157991 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ none) Parent3.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,true,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild26

namespace BB6Generated.Raw134LfLateChild27
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨false,false,0⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 157801 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨false,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨false,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild27

namespace BB6Generated.Raw134LfLateChild28
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨false,false,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨false,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨false,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild28

namespace BB6Generated.Raw134LfLateChild29
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨false,true,0⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 3 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 3 terminal = some after := by decide
theorem query : run0 sourceTable 157799 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨false,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨false,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild29

namespace BB6Generated.Raw134LfLateChild30
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨false,true,1⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 157801 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨false,true,1⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨false,true,1⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild30

namespace BB6Generated.Raw134LfLateChild31
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨false,true,2⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 10 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 10 terminal = some after := by decide
theorem query : run0 sourceTable 157806 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨false,true,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨false,true,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild31

namespace BB6Generated.Raw134LfLateChild32
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨false,true,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨false,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨false,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild32

namespace BB6Generated.Raw134LfLateChild33
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨true,false,0⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 5 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 5 terminal = some after := by decide
theorem query : run0 sourceTable 157801 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild33

namespace BB6Generated.Raw134LfLateChild34
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨true,false,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild34

namespace BB6Generated.Raw134LfLateChild35
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨true,true,0⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 7 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 7 terminal = some after := by decide
theorem query : run0 sourceTable 157803 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild35

namespace BB6Generated.Raw134LfLateChild36
def sourceTable : PartialMachine := lfTable ⟨true,false,3⟩ (some ⟨true,true,4⟩) ⟨true,false,0⟩ none ⟨true,true,0⟩
def after : Z0 := (run0 sourceTable 1 terminal).getD ⟨0,[],[]⟩
theorem continuation : run0 sourceTable 1 terminal = some after := by decide
theorem query : run0 sourceTable 157797 (project padded) = some after :=
  join0 (run0_extend (c1_extend ⟨true,false,3⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ none) Parent4.query) continuation
theorem slot : (after.q,after.l.headD false) = (4,true) := by decide
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000000 m := by
  apply weighted_of_last query ?_ (by rfl) (by decide) m hm
  intro s hs
  rw [slot] at hs
  exact assigned_otherE ⟨true,false,3⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ s hs
#print axioms safe
end BB6Generated.Raw134LfLateChild36

