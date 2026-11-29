import ZipCanonicalAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46CoverJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent10CanonicalAudit

/-- Proof-only join: independently checked child Covers can be imported
    without rebuilding their recursive audit data. The queried halt branch
    and the exact state-renaming domain are checked at the parent. -/
theorem coverSplit {B cut n : Nat} {p : PartialMachine} {s : Slot}
    (hroot : p initialSlot = some (some ⟨true,true,1⟩))
    (hsupport : TNFSupport p cut) (hcut : 0 < cut)
    (hq : zipQueryOK B p n s = true)
    (hchildren : ∀ mv : Move, mv.next.val ≤ cut →
      Cover (WeightedBound B) (refine p s (some mv))) :
    Cover (WeightedBound B) p := by
  obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hq
  cases hr : knownRun p n with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = s := by simpa [hr] using hread
    have hslot : s.1.val < cut := by
      rw [← hs]
      exact knownRun_support p cut hcut hsupport n c hr
    refine .leaf p (tnf_branch_sound B cut p s hcut hsupport hhole hslot hroot ?_ ?_ ?_)
    · rw [← hs]
      exact first_hole_weighted_halt B p n c hroot hr (by simpa [hs] using hhole)
        (by simpa [hs] using weightOK_sound p s n B hw)
    · intro mv hm
      exact (hchildren mv (Nat.le_of_lt hm)).sound
    · intro q hq w r
      exact (hchildren ⟨w,r,q⟩ (by simpa [hq])).sound

theorem coverChecked {B cut : Nat} {p : PartialMachine} {t : Audit}
    (hroot : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) (hsupport : TNFSupport p cut)
    (hcut : 0 < cut) (h : canonicalCheck B p cut t = true) :
    Cover (WeightedBound B) p :=
  (certifiedCanonical B p cut t hroot hno hsupport hcut h).toCover

#print axioms coverSplit
#print axioms coverChecked
end BB6.Agent12Raw46CoverJoin
