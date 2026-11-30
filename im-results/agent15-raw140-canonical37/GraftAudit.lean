import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent15GraftAudit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6Coverage.Agent10ZipAudit BB6.Agent10ZipAudit
/-- A mixed audit with exact semantic Covers at expensive leaves. -/
inductive Graft (B : Nat) where
  | ordinary (t : Audit)
  | bounded (p : PartialMachine) (safe : Cover (WeightedBound B) p)
  | split (n : Nat) (s : Slot) (kids : Move → Graft B)

def graftCheck (B : Nat) (p : PartialMachine) : Graft B → Bool
  | .ordinary t => zipCheck B p t
  | .bounded q _ => tableOK p q
  | .split n s kids => zipQueryOK B p n s &&
      allMoves (fun mv => graftCheck B (refine p s (some mv)) (kids mv))
termination_by structural t => t

noncomputable def certifiedGraft (B : Nat) (p : PartialMachine) (t : Graft B)
    (hroot : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p)
    (h : graftCheck B p t = true) : WeightedTNFCertificate B p 6 := by
  induction t generalizing p with
  | ordinary t => exact certifiedZip B p t hroot hno (by simpa only [graftCheck] using h)
  | bounded q safe =>
    have he : p = q := tableOK_sound p q (by simpa only [graftCheck] using h)
    subst q
    exact WeightedTNFCertificate.ofWeightedCover hroot (support6 p) hno safe
  | split n s kids ih =>
    have hv : zipQueryOK B p n s = true ∧
        allMoves (fun mv => graftCheck B (refine p s (some mv)) (kids mv)) = true := by
      simpa only [graftCheck, Bool.and_eq_true] using h
    obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hv.1
    cases hr : knownRun p n with
    | none => simp [hr] at hread
    | some c =>
      have hs : readSlot c = s := by simpa [hr] using hread
      refine .expand hroot (support6 p) (by decide) hno hr
        (by simpa [hs] using hhole)
        (by simpa [hs] using weightOK_sound p s n B hw) ?_ ?_
      · intro mv _
        have hchild := allMoves_sound _ hv.2 mv
        have hr' := refine_preserves_firstOne p s (some mv) hhole hroot
        have hn' := weightedTNFNoAssignedHalt_refine p s mv hno
        simpa only [hs] using ih mv (refine p s (some mv)) hr' hn' hchild
      · intro q hq _ _
        have hlt := q.isLt
        omega

def byGraft {B : Nat} (xs : List (Graft B)) (mv : Move) : Graft B :=
  xs[12*mv.write.toNat+6*mv.right.toNat+mv.next.val]?.getD (.ordinary (.last 0 (0,false)))

#print axioms certifiedGraft
end BB6.Agent15GraftAudit
