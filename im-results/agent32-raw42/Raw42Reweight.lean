import TNFPackedClosed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Reweight
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent32PartialCut BB6.Agent32PackedClosed BB6.Agent32Raw59QuickWeight
open BB6.Agent3PackedAudit

/-- Only the numerical weights of halting queries; no simulation, side-cycle,
    finite-automaton validity, or externally proved nonhalting check. -/
def auditWeightOK (B : Nat) (p : PartialMachine) : Audit → Bool
  | .last n s => quickWeight p s n B
  | .cycle .. => true
  | .far .. => true
  | .proven .. => true
  | .split n s kids => quickWeight p s n B &&
      allMoves (fun mv => auditWeightOK B (refine p s (some mv)) (kids mv))
termination_by structural t => t

/-- Respect the original canonical next-state cut, so aliases do not create
    additional weight obligations. A retained leaf is rejected separately by
    the original closedCheck, never discharged by this weight-only test. -/
def cutWeightOK (B cut : Nat) (p : PartialMachine) : Cut → Bool
  | .keep => true
  | .closed a => auditWeightOK B p a
  | .split n s kids => quickWeight p s n B && allMoves (fun mv =>
      if mv.next.val ≤ cut then cutWeightOK B (advanceCut cut mv) (refine p s (some mv)) (kids mv) else true)
termination_by structural t => t

theorem packedQuery_reweight {B b : Nat} {p : PartialMachine} {n : Nat} {s : Slot}
    (h : packedQueryOK B p n s = true) (hw : quickWeight p s n b = true) :
    packedQueryOK b p n s = true := by
  simp only [packedQueryOK, Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2.1,by simpa only [quickWeight_eq] using hw⟩

theorem packedQuery_weight {B : Nat} {p : PartialMachine} {n : Nat} {s : Slot}
    (h : packedQueryOK B p n s = true) : quickWeight p s n B = true := by
  simp only [packedQueryOK, Bool.and_eq_true] at h
  simpa only [quickWeight_eq] using h.2.2

theorem packedCheck_reweight (B b : Nat) (p : PartialMachine) (a : Audit)
    (hc : packedCheck B p a = true) (hw : auditWeightOK b p a = true) :
    packedCheck b p a = true := by
  induction a generalizing p with
  | last n s =>
    simp only [packedCheck, Bool.and_eq_true] at hc ⊢
    exact ⟨packedQuery_reweight hc.1 hw,hc.2⟩
  | cycle e k r z => exact hc
  | far r d C => exact hc
  | proven q safe => exact hc
  | split n s kids ih =>
    simp only [packedCheck, Bool.and_eq_true] at hc ⊢
    simp only [auditWeightOK, Bool.and_eq_true] at hw
    exact ⟨packedQuery_reweight hc.1 hw.1,allMoves_of _ (fun mv =>
      ih mv _ (allMoves_sound _ hc.2 mv) (allMoves_sound _ hw.2 mv))⟩

theorem packedCheck_weight (B : Nat) (p : PartialMachine) (a : Audit)
    (hc : packedCheck B p a = true) : auditWeightOK B p a = true := by
  induction a generalizing p with
  | last n s =>
    simp only [packedCheck, Bool.and_eq_true] at hc
    exact packedQuery_weight hc.1
  | cycle e k r z => rfl
  | far r d C => rfl
  | proven q safe => rfl
  | split n s kids ih =>
    simp only [packedCheck, Bool.and_eq_true] at hc
    simp only [auditWeightOK, Bool.and_eq_true]
    exact ⟨packedQuery_weight hc.1,allMoves_of _ (fun mv => ih mv _ (allMoves_sound _ hc.2 mv))⟩

theorem quickQuery_reweight {B b : Nat} {p : PartialMachine} {n : Nat} {s : Slot}
    (h : quickPackedQuery B p n s = true) (hw : quickWeight p s n b = true) :
    quickPackedQuery b p n s = true := by
  simp only [quickPackedQuery, Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2.1,hw⟩

theorem closedCheck_reweight (B b cut : Nat) (p : PartialMachine) (t : Cut)
    (hc : closedCheck B cut p t = true) (hw : cutWeightOK b cut p t = true) :
    closedCheck b cut p t = true := by
  induction t generalizing cut p with
  | keep => simp [closedCheck] at hc
  | closed a =>
    simp only [closedCheck, quickLeaf_eq] at hc ⊢
    exact packedCheck_reweight B b p a hc hw
  | split n s kids ih =>
    simp only [closedCheck, Bool.and_eq_true] at hc ⊢
    simp only [cutWeightOK, Bool.and_eq_true] at hw
    refine ⟨quickQuery_reweight hc.1 hw.1,allMoves_of _ ?_⟩
    intro mv
    by_cases hm : mv.next.val ≤ cut
    · simp only [if_pos hm]
      exact ih mv _ _ (by simpa only [if_pos hm] using allMoves_sound _ hc.2 mv)
        (by simpa only [if_pos hm] using allMoves_sound _ hw.2 mv)
    · simp [hm]

theorem closedCheck_weight (B cut : Nat) (p : PartialMachine) (t : Cut)
    (hc : closedCheck B cut p t = true) : cutWeightOK B cut p t = true := by
  induction t generalizing cut p with
  | keep => rfl
  | closed a =>
    simp only [closedCheck,quickLeaf_eq] at hc
    exact packedCheck_weight B p a hc
  | split n s kids ih =>
    simp only [closedCheck, Bool.and_eq_true] at hc
    simp only [cutWeightOK, Bool.and_eq_true]
    refine ⟨?_,allMoves_of _ ?_⟩
    · simp only [quickPackedQuery, Bool.and_eq_true] at hc
      exact hc.1.2.2
    · intro mv
      by_cases hm : mv.next.val ≤ cut
      · simp only [if_pos hm]
        exact ih mv _ _ (by simpa only [if_pos hm] using allMoves_sound _ hc.2 mv)
      · simp [hm]

/-- Once any original closed certificate is verified, rechecking its exact
    query weights is necessary and sufficient for the same checker at a new
    bound. No new search or nonhalting validation is required. -/
theorem closedCheck_iff_weight (B b cut : Nat) (p : PartialMachine) (t : Cut)
    (hc : closedCheck B cut p t = true) :
    closedCheck b cut p t = true ↔ cutWeightOK b cut p t = true :=
  ⟨closedCheck_weight b cut p t, closedCheck_reweight B b cut p t hc⟩

theorem cover_reweight (B b cut : Nat) (p : PartialMachine) (t : Cut)
    (hcut : 0 < cut) (hs : TNFSupport p cut)
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hn : weightedTNFNoAssignedHalt p)
    (hc : closedCheck B cut p t = true) (hw : cutWeightOK b cut p t = true) :
    Cover (WeightedBound b) p :=
  closedCover b cut p t hcut hs hr hn (closedCheck_reweight B b cut p t hc hw)

/-- A verified first-hole query contributes a necessary, not merely
    sufficient, weighted constraint: each allowed incoming delay has a
    concrete total completion halting at this very query. -/
theorem queryWeight_of_semantic (b : Nat) (p : PartialMachine) (n : Nat) (s : Slot)
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hread : (knownRun p n).map readSlot = some s) (hu : p s = none)
    (hb : ∀ m, compatible p m → WeightedBound b m) :
    quickWeight p s n b = true := by
  rw [quickWeight_eq]
  unfold weightOK
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  cases hk : knownRun p n with
  | none => simp [hk] at hread
  | some c =>
    have hs : readSlot c = s := by simpa [hk] using hread
    have hh : ∀ m, compatible (refine p s none) m → HaltsAfter m n := by
      intro m hm
      exact first_hole_halts p n c hk (by simpa [hs] using hu) m (by simpa [hs] using hm)
    exact (uniform_halter_weight_iff (refine p s none) b n
      (refine_preserves_firstOne p s none hu hr) hh).mp
      (fun m hm => hb m ((compatible_refine_iff p m s hu none).mp hm).1) d hd

theorem packedCheck_semantic_weight (B b : Nat) (p : PartialMachine) (a : Audit)
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hc : packedCheck B p a = true)
    (hb : ∀ m, compatible p m → WeightedBound b m) :
    auditWeightOK b p a = true := by
  induction a generalizing p with
  | last n s =>
    simp only [packedCheck, Bool.and_eq_true] at hc
    obtain ⟨hread,hu,_⟩ := packedQueryOK_sound hc.1
    exact queryWeight_of_semantic b p n s hr hread hu hb
  | cycle e k r z => rfl
  | far r d C => rfl
  | proven q safe => rfl
  | split n s kids ih =>
    simp only [packedCheck, Bool.and_eq_true] at hc
    simp only [auditWeightOK, Bool.and_eq_true]
    obtain ⟨hread,hu,_⟩ := packedQueryOK_sound hc.1
    refine ⟨queryWeight_of_semantic b p n s hr hread hu hb,allMoves_of _ ?_⟩
    intro mv
    exact ih mv _ (refine_preserves_firstOne p s (some mv) hu hr)
      (allMoves_sound _ hc.2 mv)
      (fun m hm => hb m ((compatible_refine_iff p m s hu (some mv)).mp hm).1)

theorem closedCheck_semantic_weight (B b cut : Nat) (p : PartialMachine) (t : Cut)
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hc : closedCheck B cut p t = true)
    (hb : ∀ m, compatible p m → WeightedBound b m) :
    cutWeightOK b cut p t = true := by
  induction t generalizing cut p with
  | keep => rfl
  | closed a =>
    simp only [closedCheck,quickLeaf_eq] at hc
    exact packedCheck_semantic_weight B b p a hr hc hb
  | split n s kids ih =>
    simp only [closedCheck, Bool.and_eq_true] at hc
    simp only [cutWeightOK, Bool.and_eq_true]
    obtain ⟨hread,hu,_⟩ := zipQueryOK_sound (by simpa only [quickPackedQuery_eq] using hc.1)
    refine ⟨queryWeight_of_semantic b p n s hr hread hu hb,allMoves_of _ ?_⟩
    intro mv
    by_cases hm : mv.next.val ≤ cut
    · simp only [if_pos hm]
      exact ih mv _ _ (refine_preserves_firstOne p s (some mv) hu hr)
        (by simpa only [if_pos hm] using allMoves_sound _ hc.2 mv)
        (fun m h => hb m ((compatible_refine_iff p m s hu (some mv)).mp h).1)
    · simp [hm]

/-- For a closed, checked cut with the original support/root hypotheses,
    the weight-only predicate characterizes the exact semantic bound over
    every compatible total machine. In particular, any failed weight-only
    test witnesses a genuine too-heavy halting completion, not a weak
    nonhalting proof technique. -/
theorem exact_bound_iff_weight (B b cut : Nat) (p : PartialMachine) (t : Cut)
    (hcut : 0 < cut) (hs : TNFSupport p cut)
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hn : weightedTNFNoAssignedHalt p)
    (hc : closedCheck B cut p t = true) :
    (∀ m, compatible p m → WeightedBound b m) ↔ cutWeightOK b cut p t = true :=
  ⟨closedCheck_semantic_weight B b cut p t hr hc,
    fun hw => (cover_reweight B b cut p t hcut hs hr hn hc hw).sound⟩

#print axioms closedCheck_iff_weight
#print axioms cover_reweight
#print axioms exact_bound_iff_weight
end BB6.Agent32Reweight
