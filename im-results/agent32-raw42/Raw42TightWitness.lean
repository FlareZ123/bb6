import Raw421LCClosedRoot_22_06Small_22
import Raw42GlobalBridge
import Raw42Reweight
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw42TightWitness
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent32PartialCut BB6.Agent32PackedClosed BB6.Agent32Raw59QuickWeight
open BB6.Agent32Raw421LC.Closed
abbrev q := refine pRoot_22_06_22_17 (5,true) (some ⟨false,false,4⟩)
def machine : Machine := fun s => (q s).getD none

theorem q_query : quickPackedQuery 100006 q 35705 (5,false) = true := by
  have hc := cRoot_22_06_22_17
  change (quickPackedQuery 100006 pRoot_22_06_22_17 40 (5,true) && allMoves (fun mv =>
    if mv.next.val ≤ 6 then closedCheck 100006 (advanceCut 6 mv) (refine pRoot_22_06_22_17 (5,true) (some mv))
      ((byMoveCut _) mv) else true)) = true at hc
  simp only [Bool.and_eq_true] at hc
  have h := allMoves_sound _ hc.2 ⟨false,false,4⟩
  change (quickPackedQuery 100006 q 35705 (5,false) && restOK q (5,false)) = true at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem witness_halts : HaltsAfter machine 35705 := by
  obtain ⟨hread,hu,_⟩ := zipQueryOK_sound (by simpa only [quickPackedQuery_eq] using q_query)
  cases hk : knownRun q 35705 with
  | none => simp [hk] at hread
  | some c =>
    have hs : readSlot c = (5,false) := by simpa [hk] using hread
    apply first_hole_halts q 35705 c hk (by simpa only [hs] using hu)
    rw [hs]
    intro s t h
    have hv : ∀ s : Fin 6, ∀ b : Bool, ∀ t : Transition,
      refine q (5,false) none (s,b) = some t → machine (s,b) = t := by decide
    exact hv s.1 s.2 t h

theorem witness_compatible : compatible BB6.Agent17Raw42GlobalBridge.literal machine := by
  intro s t h
  have hv : ∀ q : Fin 6, ∀ b : Bool, ∀ t : Transition,
      BB6.Agent17Raw42GlobalBridge.literal (q,b) = some t → machine (q,b) = t := by decide
  exact hv s.1 s.2 t h

theorem witness_delay : 0 ∈ delays (zeroNext machine) 0 := by decide

theorem witness_not_35705 : ¬ WeightedBound 35705 machine := by
  intro h
  have h' := h 35705 0 witness_halts witness_delay
  omega

theorem literal_lower : ¬ (∀ m, compatible BB6.Agent17Raw42GlobalBridge.literal m → WeightedBound 35705 m) := by
  intro h
  exact witness_not_35705 (h machine witness_compatible)

#print axioms literal_lower
end BB6.Agent32Raw42TightWitness
