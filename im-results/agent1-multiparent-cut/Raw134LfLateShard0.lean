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

