import ZipCanonicalAudit

namespace BB6.Agent50Raw48SemanticCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent10CanonicalAudit

/-- An opaque semantic boundary, so replay of descendants is unnecessary
    during composition. The source TNF support conditions remain explicit. -/
def Certified (B : Nat) (p : PartialMachine) (cut : Nat) : Prop :=
    p initialSlot = some (some ⟨true,true,1⟩) →
    weightedTNFNoAssignedHalt p → TNFSupport p cut → 0 < cut →
    ∀ m, compatible p m → WeightedBound B m

theorem checked_sound {B p cut} (t : Audit)
    (h : canonicalCheck B p cut t = true) : Certified B p cut :=
  fun hr hn hs hc => (certifiedCanonical B p cut t hr hn hs hc h).sound

theorem split_sound {B p cut n s}
    (hq : zipQueryOK B p n s = true)
    (kids : ∀ mv, mv.next.val ≤ cut → Certified B (refine p s (some mv)) (nextCut cut mv)) :
    Certified B p cut := by
  intro hr hn hs hc
  obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hq
  cases hrun : knownRun p n with
  | none => simp [hrun] at hread
  | some c =>
    have he : readSlot c = s := by simpa [hrun] using hread
    have hslot : s.1.val < cut := by
      rw [← he]
      exact knownRun_support p cut hc hs n c hrun
    apply tnf_branch_sound B cut p s hc hs hhole hslot hr
    · simpa only [he] using first_hole_weighted_halt B p n c hr hrun
        (by simpa only [he] using hhole) (by simpa only [he] using weightOK_sound p s n B hw)
    · intro mv hlt
      have hchild := kids mv (Nat.le_of_lt hlt)
      have hroot' := refine_preserves_firstOne p s (some mv) hhole hr
      have hno' := weightedTNFNoAssignedHalt_refine p s mv hn
      have hs' := refine_support p s mv cut cut hs (Nat.le_refl _) hslot hlt
      exact (by simpa only [nextCut,if_pos hlt] using hchild : Certified B (refine p s (some mv)) cut) hroot' hno' hs' hc
    · intro q hq w r
      let mv : Move := ⟨w,r,q⟩
      have hlt : ¬ mv.next.val < cut := by simp [mv,hq]
      have hle : mv.next.val ≤ cut := by simp [mv,hq]
      have hchild := kids mv hle
      have hroot' := refine_preserves_firstOne p s (some mv) hhole hr
      have hno' := weightedTNFNoAssignedHalt_refine p s mv hn
      have hs' := refine_support p s mv cut (cut+1) hs (by omega) (by omega) (by simpa [mv,hq])
      exact (by simpa only [nextCut,if_neg hlt] using hchild : Certified B (refine p s (some mv)) (cut+1)) hroot' hno' hs' (by omega)

#print axioms checked_sound
#print axioms split_sound
end BB6.Agent50Raw48SemanticCut
