import Raw43B1LEE1LFSharp
import Raw43SharpWitness
namespace BB6.Agent25Raw43B1LEE1LFExact
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent25Raw43B1LE_E1LF
open BB6.Agent25Raw43B1LEE1LFSharp BB6.Agent25Raw43SharpWitness

theorem exact_weighted_maximum (B : Nat) :
    (∀ m, compatible p43child m → WeightedBound B m) ↔ 11287 ≤ B := by
  constructor
  · exact witness_no_smaller B
  · intro hB m hm k d hk hd
    exact Nat.le_trans (all_completions m hm k d hk hd) hB

#print axioms exact_weighted_maximum
end BB6.Agent25Raw43B1LEE1LFExact
