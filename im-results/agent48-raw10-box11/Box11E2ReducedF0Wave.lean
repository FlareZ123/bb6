import Box11E2ReducedF0
import F0Wave

namespace BB6.Agent48Box11E2ReducedF0Wave
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
set_option maxHeartbeats 0

def codes : Array Nat := #[8,2,11,20,17,13,11,1,2,21,25,5]

theorem table_eq : BB6.Agent48F0BlankRight.table = fromCodes codes := by
  funext s
  rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes codes) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact BB6.Agent48F0Wave.never m hm

def residualCodes : List (Array Nat) := [
  #[8,10,11,20,17,13,11,5,2,22,4,25],
  #[8,10,11,20,17,13,11,13,2,22,4,25]]

theorem residual_count : residualCodes.length = 2 := by decide +kernel
theorem single_hole : residualCodes.all (fun a => a.toList.count 25 == 1) = true := by decide +kernel
theorem cover : BB6.Agent48Box11E2ReducedF0.residualCodes.all
    (fun ds => ds == codes || residualCodes.contains ds) = true := by decide +kernel

/-- Consume the arbitrary-tail traveling wave at the same weighted cap. -/
theorem source_weighted (B : Nat) (hB : 580812725 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ ds ∈ residualCodes, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2ReducedF0.source_weighted B hB m hm he
  intro ds hd hc
  have hh := List.all_eq_true.mp cover ds hd
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hh
  rcases hh with h|h
  · subst ds
    intro k d hk hdelay
    have h := never m hc (k+1)
    rw [hk.2] at h
    contradiction
  · exact hres ds h hc

#print axioms table_eq
#print axioms never
#print axioms source_weighted
#print axioms residual_count
#print axioms single_hole
end BB6.Agent48Box11E2ReducedF0Wave
