import Raw43B1LE_E1LFShard_root_18_00
import TightAuditWeight
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43SharpWitness
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent25TightAudit
open BB6.Agent25Raw43B1LE_E1LF
abbrev witnessPartial : PartialMachine := refine p_root_18_00_20 (2,true) (some ⟨false,true,5⟩)
def witness : Machine := fun s => (witnessPartial s).getD none

theorem witness_compatible : compatible witnessPartial witness := by
  intro s t h
  simp [witness,h]

theorem witness_child_compatible : compatible p43child witness := by
  have h₁ := (compatible_refine_iff p_root_18_00_20 witness (2,true) (by decide) (some ⟨false,true,5⟩)).mp witness_compatible
  have h₂ := (compatible_refine_iff p_root_18_00 witness (5,false) (by decide) (some ⟨true,true,2⟩)).mp h₁.1
  have h₃ := (compatible_refine_iff (refine p43child (5,true) (some ⟨true,true,0⟩)) witness (0,true) (by decide) (some ⟨false,false,0⟩)).mp h₂.1
  exact ((compatible_refine_iff p43child witness (5,true) (by decide) (some ⟨true,true,0⟩)).mp h₃.1).1

/-- Extract the previously checked query, without replaying its 11,286 moves. -/
theorem witness_query : zipQueryOK 11292 witnessPartial 11286 (4,true) = true := by
  have h := c_root_18_00_20
  simp only [t_root_18_00_20, zipCheck, Bool.and_eq_true] at h
  have hk := allMoves_sound _ h.2 ⟨false,true,5⟩
  change zipCheck 11292 witnessPartial (.last 11286 (4,true)) = true at hk
  simp only [zipCheck, Bool.and_eq_true] at hk
  exact hk.1

theorem witness_halts : HaltsAfter witness 11286 := by
  obtain ⟨hr,hole,_⟩ := zipQueryOK_sound witness_query
  cases hc : knownRun witnessPartial 11286 with
  | none => simp [hc] at hr
  | some c =>
    have hs : readSlot c = (4,true) := by simpa [hc] using hr
    have hrun := knownRun_sound witnessPartial witness witness_compatible 11286 c hc
    have hh : witness (readSlot c) = none := by rw [hs]; rfl
    constructor
    · change (run witness 11286 blank).isSome = true
      rw [hrun]
      rfl
    · change (run witness 11286 blank).bind (rawStep witness) = none
      rw [hrun]
      simp [rawStep,hh]

theorem witness_delay : 0 ∈ delays (zeroNext witness) 0 := by decide

theorem witness_no_smaller (B : Nat) (h : ∀ m, compatible p43child m → WeightedBound B m) : 11287 ≤ B :=
  h witness witness_child_compatible 11286 0 witness_halts witness_delay

#print axioms witness_no_smaller
end BB6.Agent25Raw43SharpWitness
