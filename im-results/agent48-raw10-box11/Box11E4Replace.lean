import Box11E4Extend

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4Replace
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent48Box11E4Extend
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)

/-- Replace selected old branch cylinders by a small, explicitly declared
    sufficient residual set. Extra cylinders need not equal the exact
    intersection with the old frontier; the new obligations are conservative. -/
def replacementResiduals (bs : List Nat) (rs : List (Array Nat)) (tree : Tree) :
    List (Array Nat) := extendedResiduals bs tree ++ rs

theorem source_branch_sound_replace (B : Nat) (bs : List Nat) (rs : List (Array Nat))
    (hB : 4266 ≤ B) (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (hc : ∀ b ∈ bs, m (1,true) = decode b →
      (∀ ds ∈ rs, compatible (fromCodes ds) m → WeightedBound B m) →
      WeightedBound B m)
    (h : ∀ ds ∈ replacementResiduals bs rs tree,
      compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  apply source_branch_sound_extend B bs hB tree m hm he
  · intro b hb hq
    apply hc b hb hq
    intro ds hd hp
    exact h ds (List.mem_append.mpr (Or.inr hd)) hp
  · intro ds hd hp
    exact h ds (List.mem_append.mpr (Or.inl hd)) hp

/-- A lower-threshold conditional proof may be used at any larger common
    bound. Residual assumptions are needed only on a counterexample to that
    larger bound, where a compatible certified residual is contradictory. -/
theorem conditional_weighted_weaken (B C : Nat) (rs : List (Array Nat))
    (hBC : C ≤ B) (m : Machine)
    (hc : (∀ ds ∈ rs, compatible (fromCodes ds) m → False) → WeightedBound C m)
    (hr : ∀ ds ∈ rs, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  by_cases hg : WeightedBound B m
  · exact hg
  · have hsmall := hc (fun ds hd hp => hg (hr ds hd hp))
    intro k d hk hd
    exact Nat.le_trans (hsmall k d hk hd) hBC

#print axioms source_branch_sound_replace
#print axioms conditional_weighted_weaken
end BB6.Agent48Box11E4Replace
