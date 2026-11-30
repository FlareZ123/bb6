import Raw46Root
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit

theorem weighted_of_children_at (B : Nat) (hB : 7014 ≤ B) (h : ∀ mv ∈ unresolved, ∀ m, compatible (child mv) m → WeightedBound B m) :
    ∀ m, compatible parent m → WeightedBound B m := by
  have halt : ∀ m, compatible (refine parent (2,true) none) m → WeightedBound B m := by
    have H := firstQuery
    cases hr : knownRun parent 6 with
    | none => simp [hr] at H
    | some c =>
      have hs : readSlot c = (2,true) := by simpa [hr] using H
      have hh : parent (readSlot c) = none := by rw [hs]; decide
      have hw : ∀ d ∈ possibleDelays (refine parent (readSlot c) none) 0, d+6+1 ≤ B := by
        rw [hs]
        intro d hd
        exact Nat.le_trans (weightOK_sound parent (2,true) 6 7014 (by decide) d hd) hB
      simpa only [hs] using first_hole_weighted_halt B parent 6 c parent_root hr hh hw
  apply tnf_branch_sound B 4 parent (2,true) (by decide) parent_support (by decide) (by decide) parent_root halt
  · intro mv hlt
    rcases mv with ⟨w,r,q⟩
    change q.val < 4 at hlt
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hq with rfl|rfl|rfl|rfl <;> cases w <;> cases r
    · intro m hm; exact weighted_never B m (cycle0LA m hm)
    · exact h _ (by decide)
    · exact h _ (by decide)
    · exact h _ (by decide)
    · intro m hm; exact weighted_never B m (cycle0LB m hm)
    · exact h _ (by decide)
    · exact h _ (by decide)
    · exact h _ (by decide)
    · intro m hm; exact weighted_never B m (cycle0LC m hm)
    · intro m hm; exact weighted_never B m (cycle0RC m hm)
    · intro m hm; exact weighted_never B m (cycle1LC m hm)
    · intro m hm; exact weighted_never B m (cycle1RC m hm)
    · intro m hm; exact weighted_never B m (cycle0LD m hm)
    · intro m hm; exact weighted_never B m (cycle0RD m hm)
    · intro m hm; exact weighted_never B m (cycle1LD m hm)
    · intro m hm; exact weighted_never B m (cycle1RD m hm)
  · intro q hq w r
    have H : q = 4 := by omega
    subst q
    cases w <;> cases r <;> exact h _ (by decide)

theorem cover_of_children_at (B : Nat) (hB : 7014 ≤ B) (h : ∀ mv ∈ unresolved, Cover (WeightedBound B) (child mv)) :
    Cover (WeightedBound B) parent :=
  .leaf parent (weighted_of_children_at B hB (fun mv hm => (h mv hm).sound))
#print axioms weighted_of_children_at
#print axioms cover_of_children_at
end BB6.Agent12Raw46
