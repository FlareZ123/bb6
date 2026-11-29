import ZeroLABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54ZeroLA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- Every surviving literal table still contains the initial 1RB row. -/
theorem residual_first (B : Nat) (p : PartialMachine) (cut : Nat) (t : Cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hc : check B p cut t = true) :
    ∀ e ∈ residuals p cut t, e.2 initialSlot = some (some ⟨true,true,1⟩) := by
  induction t generalizing p cut with
  | unresolved =>
    intro e he
    simp [residuals] at he
    simpa [he] using hf
  | closed _ | bounded _ _ _ | state _ => simp [residuals]
  | split n s kids ih =>
    have hv : zipQueryOK B p n s = true ∧
        allMoves (fun mv => if mv.next.val ≤ cut then
          check B (refine p s (some mv)) (nextCut cut mv) (kids mv) else true) = true := by
      simpa only [BB6.Agent46CanonicalCut.check,Bool.and_eq_true] using hc
    obtain ⟨_,hhole,_⟩ := zipQueryOK_sound hv.1
    intro e he
    simp only [residuals] at he
    obtain ⟨mv,hmv,he⟩ := List.mem_flatMap.mp he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    have hle : mv.next.val ≤ cut := of_decide_eq_true (List.mem_filter.mp hmv).2
    have hk := allMoves_sound _ hv.2 mv
    simp only [hle,if_pos] at hk
    exact ih mv (refine p s (some mv)) (nextCut cut mv)
      (refine_preserves_firstOne p s (some mv) hhole hf) hk e' he'

/-- The checked cut reduces the exact raw parent to only its listed residual tables. -/
theorem conditional (B : Nat) (p : PartialMachine) (t : Cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hc : check B p 6 t = true)
    (hn : weightedTNFNoAssignedHalt p)
    (hr : ∀ e ∈ residuals p 6 t, ∀ m, compatible e.2 m → WeightedBound B m)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases sound B p 6 t (by decide) (BB6.Agent50TNFPilot.support6 p) hf hn hc m
      (BB6.Agent47CanonicalFrontier.compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · exact hb
  · exact safe_quotient (residual_first B p 6 t hf hc e he) (hr e he) m hq

#print axioms residual_first
#print axioms conditional
end BB6.Agent43.Raw54ZeroLA
