import Raw19_0La
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent17Raw19LaAssembly
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent1Raw19_0La BB6.Agent10ZipAudit

def ChildBound (T : Nat) (mv : Move) : Prop :=
  ∀ m, compatible (child mv) m → WeightedBound T m

theorem liftClosed (T : Nat) (hT : 1000 ≤ T) (mv : Move)
    (hc : Cover (WeightedBound 1000) (child mv)) : ChildBound T mv := by
  intro m hm k d hk hd
  exact Nat.le_trans (hc.sound m hm k d hk hd) hT

/-- Assemble exactly the five missing canonical A1 children of the accepted
    C1=0LA refinement, preserving the eleven source-checked old children. -/
theorem close (T : Nat) (hT : 1000 ≤ T)
    (la : ChildBound T ⟨true,false,0⟩)
    (ld0 : ChildBound T ⟨false,false,3⟩)
    (rd0 : ChildBound T ⟨false,true,3⟩)
    (ld1 : ChildBound T ⟨true,false,3⟩)
    (rd1 : ChildBound T ⟨true,true,3⟩) :
    Cover (WeightedBound T) parent := by
  have allChildren (mv : Move) (hv : mv.next.val ≤ 3) : ChildBound T mv := by
    rcases mv with ⟨w,r,q⟩
    change q.val ≤ 3 at hv
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hq with rfl|rfl|rfl|rfl
    all_goals cases w <;> cases r
    · exact liftClosed T hT _ child_cover00
    · exact liftClosed T hT _ child_cover06
    · exact la
    · exact liftClosed T hT _ child_cover18
    · exact liftClosed T hT _ child_cover01
    · exact liftClosed T hT _ child_cover07
    · exact liftClosed T hT _ child_cover13
    · exact liftClosed T hT _ child_cover19
    · exact liftClosed T hT _ child_cover02
    · exact liftClosed T hT _ child_cover08
    · exact liftClosed T hT _ child_cover14
    · exact liftClosed T hT _ child_cover20
    · exact ld0
    · exact rd0
    · exact ld1
    · exact rd1
  have hh : ∀ m, compatible (refine parent (0,true) none) m → WeightedBound 1000 m := by
    obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound parent_query
    cases hr : knownRun parent 4 with
    | none => simp [hr] at hread
    | some c =>
      have hs : readSlot c = (0,true) := by simpa [hr] using hread
      rw [← hs]
      exact first_hole_weighted_halt 1000 parent 4 c parent_root hr
        (by simpa only [hs] using hhole)
        (by simpa only [hs] using BB6.Agent50TNFPilot.weightOK_sound parent (0,true) 4 1000 hw)
  apply Cover.leaf
  apply tnf_branch_sound T 3 parent (0,true) (by decide) parent_support (by decide) (by decide) parent_root
  · intro m hm k d hk hd
    exact Nat.le_trans (hh m hm k d hk hd) hT
  · intro mv hv
    exact allChildren mv (Nat.le_of_lt hv)
  · intro q hq w r
    exact allChildren ⟨w,r,q⟩ (by simp only [hq,Nat.le_refl])

#print axioms close
end BB6.Agent17Raw19LaAssembly
