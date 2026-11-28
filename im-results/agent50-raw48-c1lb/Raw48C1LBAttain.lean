import Raw48C1LBBase

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw48C1LB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath

abbrev p1 := refine parent (0,true) (some ⟨true,false,4⟩)
abbrev p2 := refine p1 (1,true) (some ⟨false,false,0⟩)
abbrev p3 := refine p2 (4,false) (some ⟨true,true,5⟩)
abbrev p4 := refine p3 (4,true) (some ⟨false,true,2⟩)
abbrev witnessPartial := refine p4 (5,true) (some ⟨true,true,4⟩)
abbrev witness := weightedTNFDefaultCompletion witnessPartial

theorem witness_compatible : compatible parent witness := by
  have h5 := weightedTNFDefaultCompletion_compatible witnessPartial
  have h4 := refine_preserves_compat p4 witness (5,true) (some ⟨true,true,4⟩) (by decide) h5
  have h3 := refine_preserves_compat p3 witness (4,true) (some ⟨false,true,2⟩) (by decide) h4
  have h2 := refine_preserves_compat p2 witness (4,false) (some ⟨true,true,5⟩) (by decide) h3
  have h1 := refine_preserves_compat p1 witness (1,true) (some ⟨false,false,0⟩) (by decide) h2
  exact refine_preserves_compat parent witness (0,true) (some ⟨true,false,4⟩) (by decide) h1

theorem witness_halts : HaltsAfter witness 187 := by
  have hread : (knownRun witnessPartial 187).map readSlot = some (5,false) := by decide
  have h1 := weightedTNFNoAssignedHalt_refine parent (0,true) ⟨true,false,4⟩ parent_nohalt
  have h2 := weightedTNFNoAssignedHalt_refine p1 (1,true) ⟨false,false,0⟩ h1
  have h3 := weightedTNFNoAssignedHalt_refine p2 (4,false) ⟨true,true,5⟩ h2
  have h4 := weightedTNFNoAssignedHalt_refine p3 (4,true) ⟨false,true,2⟩ h3
  have h5 := weightedTNFNoAssignedHalt_refine p4 (5,true) ⟨true,true,4⟩ h4
  apply (weightedTNF_halt_iff_firstHole witnessPartial h5 187).2
  cases hr : knownRun witnessPartial 187 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = (5,false) := by simpa [hr] using hread
    exact ⟨c,rfl,by rw [hs]; decide⟩

theorem lower_bound (B : Nat) (h : ∀ m, compatible parent m → WeightedBound B m) : 188 ≤ B := by
  have hz := firstOne_terminal parent parent_root witness witness_compatible
  have hd : 0 ∈ delays (zeroNext witness) 0 := (mem_delays_iff hz).mpr ⟨0, TerminalPath.stop 0 hz⟩
  have hb := h witness witness_compatible 187 0 witness_halts hd
  omega

#print axioms witness_compatible
#print axioms witness_halts
#print axioms lower_bound
end BB6.Agent50Raw48C1LB
