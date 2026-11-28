import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25TightAudit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- Only queries near the new bound need an exact incoming-delay check. -/
def tightWeightOK (B : Nat) (p : PartialMachine) (n : Nat) (s : Slot) : Bool :=
  if n + 6 ≤ B then true else weightOK p s n B

theorem tightWeight_sound {B p n s} (h : tightWeightOK B p n s = true) :
    weightOK p s n B = true := by
  unfold tightWeightOK at h
  split at h
  next hcap =>
    unfold weightOK
    apply List.all_eq_true.mpr
    intro d hd
    have hd' : d < 6 := List.mem_range.mp (List.mem_filter.mp hd).1
    exact decide_eq_true (by omega)
  next _ => exact h

/-- This checker never replays a trace or rechecks a nonhalting certificate. -/
def tightAuditOK (B : Nat) (p : PartialMachine) : Audit → Bool
  | .last n s => tightWeightOK B p n s
  | .split n s kids => tightWeightOK B p n s &&
      allMoves (fun mv => tightAuditOK B (refine p s (some mv)) (kids mv))
  | _ => true
termination_by structural t => t

theorem query_rebound {B C p n s} (h : zipQueryOK C p n s = true)
    (hw : tightWeightOK B p n s = true) : zipQueryOK B p n s = true := by
  simp only [zipQueryOK, Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2.1,tightWeight_sound hw⟩

theorem rebound (B C : Nat) (t : Audit) (p : PartialMachine)
    (h : zipCheck C p t = true) (hw : tightAuditOK B p t = true) :
    zipCheck B p t = true := by
  induction t generalizing p with
  | last n s =>
    simp only [zipCheck, Bool.and_eq_true] at h ⊢
    exact ⟨query_rebound h.1 hw,h.2⟩
  | cycle e k r b => exact h
  | far rev d cert => exact h
  | proven q safe => exact h
  | split n s kids ih =>
    simp only [zipCheck, Bool.and_eq_true] at h ⊢
    simp only [tightAuditOK, Bool.and_eq_true] at hw
    refine ⟨query_rebound h.1 hw.1, allMoves_of _ ?_⟩
    intro mv
    exact ih mv _ (allMoves_sound _ h.2 mv) (allMoves_sound _ hw.2 mv)

#print axioms tightWeight_sound
#print axioms rebound
end BB6.Agent25TightAudit
