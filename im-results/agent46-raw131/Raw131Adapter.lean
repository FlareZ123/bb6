import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46CanonicalCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
theorem residual_root (B : Nat) (p : PartialMachine) (cut : Nat) (t : Cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hc : check B p cut t = true) :
    ∀ e ∈ residuals p cut t, e.2 initialSlot = some (some ⟨true,true,1⟩) := by
  induction t generalizing p cut with
  | unresolved =>
    intro e he
    have hh : e = ([],p) := by simpa [residuals] using he
    subst e
    exact hf
  | closed _ | bounded _ _ _ | state _ =>
    simp [residuals]
  | split n s kids ih =>
    have hv : BB6.Agent10ZipAudit.zipQueryOK B p n s = true ∧
        BB6.Agent31ThreeHole.allMoves (fun mv =>
          if mv.next.val ≤ cut then check B (refine p s (some mv)) (nextCut cut mv) (kids mv)
          else true) = true := by
      simpa only [check,Bool.and_eq_true] using hc
    obtain ⟨_,hhole,_⟩ := BB6.Agent10ZipAudit.zipQueryOK_sound hv.1
    intro e he
    simp only [residuals] at he
    obtain ⟨mv,hmv,he⟩ := List.mem_flatMap.mp he
    obtain ⟨e',he',heq⟩ := List.mem_map.mp he
    have hle : mv.next.val ≤ cut := of_decide_eq_true (List.mem_filter.mp hmv).2
    have hchild := BB6.Agent31ThreeHole.allMoves_sound _ hv.2 mv
    rw [if_pos hle] at hchild
    rw [← heq]
    exact ih mv _ _ (refine_preserves_firstOne p s (some mv) hhole hf) hchild e' he'

theorem bound_of_residuals (B T : Nat) (p : PartialMachine) (cut : Nat) (t : Cut)
    (hBT : B ≤ T) (hc : 0 < cut) (hs : TNFSupport p cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hn : weightedTNFNoAssignedHalt p) (hcheck : check B p cut t = true)
    (hrest : ∀ e ∈ residuals p cut t, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound T m := by
  rcases sound B p cut t hc hs hf hn hcheck m hm with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hBT
  · exact safe_quotient (residual_root B p cut t hf hcheck e he) (hrest e he) m hq

#print axioms bound_of_residuals
end BB6.Agent46CanonicalCut
