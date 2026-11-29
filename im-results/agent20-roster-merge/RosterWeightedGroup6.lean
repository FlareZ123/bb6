import RosterWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- Group 6 component {0,4}: member 4 dominates member 0 after exact
    blank-delay accounting (primitive deficit 5, target delay 2). -/
def group6aWitness : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RC---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---",
   [2,7,9,4,23,20,21,12,14,7,3,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩

def group6aTarget : Machine := toAgent8Machine (literal group6aWitness.second)
def group6aSource : Machine := toAgent8Machine (literal group6aWitness.first)

theorem group6aValid : Valid group6aWitness := by decide

theorem group6aTargetDelays :
    delays (zeroNext group6aTarget) 0 = [0,1,2] := by decide

theorem group6aSourceDelays :
    delays (zeroNext group6aSource) 0 = [0] := by decide

theorem group6aWeightedTransfer (B : Nat)
    (h : WeightedBound B group6aSource) :
    WeightedBound B group6aTarget := by
  have hv : Valid group6aWitness.reverse :=
    reverse_valid group6aWitness group6aValid
  apply valid_weighted_bound group6aWitness.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext group6aTarget) 0 := by
      simpa [group6aTarget, group6aWitness, Witness.reverse] using hd
    rw [group6aTargetDelays] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext group6aSource) 0 := by
      rw [group6aSourceDelays]
      simp
    simpa [group6aSource, group6aWitness, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [group6aSource, group6aWitness, Witness.reverse] using h

/-- Group 6 component {3,5}: the same exact weighted transfer for the
    second two-member component, with its own canonical table and maps. -/
def group6bWitness : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RC---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LA---",
   [2,9,9,4,23,1,15,18,14,7,3,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩

def group6bTarget : Machine := toAgent8Machine (literal group6bWitness.second)
def group6bSource : Machine := toAgent8Machine (literal group6bWitness.first)

theorem group6bValid : Valid group6bWitness := by decide

theorem group6bTargetDelays :
    delays (zeroNext group6bTarget) 0 = [0,1,2] := by decide

theorem group6bSourceDelays :
    delays (zeroNext group6bSource) 0 = [0] := by decide

theorem group6bWeightedTransfer (B : Nat)
    (h : WeightedBound B group6bSource) :
    WeightedBound B group6bTarget := by
  have hv : Valid group6bWitness.reverse :=
    reverse_valid group6bWitness group6bValid
  apply valid_weighted_bound group6bWitness.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext group6bTarget) 0 := by
      simpa [group6bTarget, group6bWitness, Witness.reverse] using hd
    rw [group6bTargetDelays] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext group6bSource) 0 := by
      rw [group6bSourceDelays]
      simp
    simpa [group6bSource, group6bWitness, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [group6bSource, group6bWitness, Witness.reverse] using h

#print axioms group6aWeightedTransfer
#print axioms group6bWeightedTransfer

end BB6.RosterMerge
