import Box11BranchCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11E4Cut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (code decode code_ok fromCodes)
open BB6.Agent48Box11Branch (entry source_compatible)

def remainingB1 : List Nat := [2,4,8,12,18,19,20,21,22,23,24]

theorem source_b1halt (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4) (hq : m (1,true) = decode 0) :
    WeightedBound 13 m := by
  have hi := source_compatible 0 4 m hm (by decide) (by decide) hq he
  exact ordinary_weighted 13 8 (by decide) m
    (haltCheck_sound 8 (fromCodes (entry 0 4)) 7 (by decide +kernel) m hi)

-- Each complete B1 branch is supplied by its source-bound proof.
theorem cut (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (h1 : m (1,true) = decode 1 → WeightedBound 549 m)
    (h3 : m (1,true) = decode 3 → WeightedBound 562 m)
    (h10 : m (1,true) = decode 10 → WeightedBound 519 m)
    (h13 : m (1,true) = decode 13 → WeightedBound 407 m)
    (h14 : m (1,true) = decode 14 → WeightedBound 883 m)
    (h15 : m (1,true) = decode 15 → WeightedBound 591 m)
    (h16 : m (1,true) = decode 16 → WeightedBound 4261 m)
    (h17 : m (1,true) = decode 17 → WeightedBound 710 m)
    (hres : ∀ b ∈ remainingB1, m (1,true) = decode b → WeightedBound 4261 m) :
    WeightedBound 4261 m := by
  have hb := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hr : m (1,true) ∈ BB6.Agent48Box11.b1Codes.map decode := by
    simpa [BB6.Agent48Box11.baseBox, BB6.Agent48Box11.initial, BB6.Agent49Box6.index, BB6.Agent49Box6.fromCodes] using hb (1,true)
  obtain ⟨b, hb, hq⟩ := List.mem_map.mp hr
  have hc : b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 10 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b ∈ remainingB1 := by
    simp only [BB6.Agent48Box11.b1Codes, remainingB1, List.mem_cons, List.mem_nil_iff, or_false] at hb ⊢
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  · intro k d hk hd
    have h := source_b1halt m hm he hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h1 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h3 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h10 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h13 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h14 hq.symm k d hk hd
    omega
  · intro k d hk hd
    have h := h15 hq.symm k d hk hd
    omega
  · exact h16 hq.symm
  · intro k d hk hd
    have h := h17 hq.symm k d hk hd
    omega
  · exact hres b hr hq.symm
#print axioms source_b1halt
#print axioms cut
end BB6.Agent48Box11E4Cut
