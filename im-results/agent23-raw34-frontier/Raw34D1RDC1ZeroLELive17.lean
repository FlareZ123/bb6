import Raw34D1RDC1ZeroLELive18
import Raw34D1RDC1ZeroLEE0Code25

namespace BB6.Agent23Raw34D1RDC1ZeroLELive17
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
open BB6.Agent23Raw34D1RDC1ZeroLELive18

def remaining : List Nat := [2,3,4,5,6,7,13,14,15,16,17,18,19,20,21,23,24]
theorem live_count : remaining.length = 17 := by decide

theorem cover_from_live17 (B : Nat) (hB : 2374 ≤ B)
    (h : ∀ a ∈ remaining, Cover (WeightedBound B) (child a)) :
    Cover (WeightedBound B) parent := by
  apply cover_from_live18 B (Nat.le_trans (by decide : 400 ≤ 2374) hB)
  intro a ha
  by_cases h25 : a = 25
  · subst a
    exact lift hB BB6.Agent23Raw34D1RDC1ZeroLEE0Code25.cover
  · apply h a
    simp [BB6.Agent23Raw34D1RDC1ZeroLELive18.remaining, remaining] at ha ⊢
    omega

#print axioms cover_from_live17
end BB6.Agent23Raw34D1RDC1ZeroLELive17
