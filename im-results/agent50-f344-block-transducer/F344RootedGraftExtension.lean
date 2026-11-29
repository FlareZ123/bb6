import F344RootedGraft

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344GraftExtension

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent39F344RootedGraft
open BB6.Agent45Raw0FARPaths
open BB6.Agent47RootZero
open BB6.Agent50TNFPilot

/-- Construct a weighted nonhalting leaf from any checked finite residual witness. -/
def closeByWitness {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (w : ResidualNonhaltWitness)
    (hOK : residualWitnessOK (stepAt p n mv) w = true) :
    WeightedTNFCertificate 7014 (stepAt p n mv) 6 :=
  WeightedTNFCertificate.nonhalt
    (RawRootPath.rootRow (stepAt_path hp n mv hRun hHole))
    (BB6.Agent50TNFPilot.support6 (stepAt p n mv))
    (RawRootPath.noAssignedHalt (stepAt_path hp n mv hRun hHole))
    (residualWitnessOK_sound (stepAt p n mv) w hOK)

/-- The step-3 off-path assignment C0=0LA returns to the blank configuration
    after four transitions. -/
def f344_c0_loop_move : Move := ⟨false, false, 0⟩

def f344_c0_loop_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p1 3 f344_c0_loop_move) 6 :=
  closeByWitness f344_path1 3 f344_c0_loop_move f344_run3 f344_hole3
    (.lasso 4) (by decide)

/-- Close all checked blank-ray children at a branch, retaining all other
    off-path children as residuals. -/
def expandOnlyWithClosures {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (hWeight :
      ∀ d ∈ possibleDelays (refine p (readSlot (knownConfig p n)) none) 0,
        d + n + 1 ≤ 7014)
    (closedFor : (actual : Move) →
      Option (WeightedTNFCertificate 7014 (stepAt p n actual) 6))
    (child : RootedFrontier 7014 (stepAt p n mv)) :
    RootedFrontier 7014 p :=
  RootedFrontier.expand hp (knownRun_getD p n hRun) hHole hWeight
    (fun actual =>
      if h : actual = mv then by
        subst actual
        exact child
      else
        match closedFor actual with
        | some cert =>
            RootedFrontier.closed (stepAt_path hp n actual hRun hHole) cert
        | none =>
            RootedFrontier.residual (stepAt_path hp n actual hRun hHole))

/-- Structural residual count: the proof-bearing continuation contributes
    its length, and each unclosed off-path sibling contributes exactly one. -/
theorem expandOnlyWithClosures_residual_count {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (hWeight :
      ∀ d ∈ possibleDelays (refine p (readSlot (knownConfig p n)) none) 0,
        d + n + 1 ≤ 7014)
    (closedFor : (actual : Move) →
      Option (WeightedTNFCertificate 7014 (stepAt p n actual) 6))
    (child : RootedFrontier 7014 (stepAt p n mv)) :
    (residuals (expandOnlyWithClosures hp n mv hRun hHole hWeight closedFor child)).length =
      allMoves.countP (fun a => decide (a = mv)) * (residuals child).length +
      allMoves.countP (fun a => !decide (a = mv) && !(closedFor a).isSome) := by
  calc
    _ = (allMoves.map (fun a => if decide (a = mv) then (residuals child).length
          else if (closedFor a).isSome then 0 else 1)).sum := by
      simp only [expandOnlyWithClosures, residuals, List.length_flatMap, List.length_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases h : a = mv
      · subst a
        simp <;> rfl
      · cases hC : closedFor a <;> simp [h, hC, residuals]
    _ = _ := sumBranchCounts _ _ _ _

/-- At step 3, C0 alternatives entering a closed blank-transition ray are
    certified by finite ray witnesses; C0=0LA is the four-step lasso. -/
def f344_c0_closedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p1 3 actual) 6) :=
  if h : actual = f344_c0_loop_move then
    some (by
      subst actual
      exact f344_c0_loop_certificate)
  else if h : actual = ⟨false, false, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path1 3 ⟨false, false, 2⟩ f344_run3 f344_hole3
        (.ray 5 false 4) (by decide))
  else if h : actual = ⟨false, true, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path1 3 ⟨false, true, 2⟩ f344_run3 f344_hole3
        (.ray 3 true 4) (by decide))
  else if h : actual = ⟨true, false, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path1 3 ⟨true, false, 2⟩ f344_run3 f344_hole3
        (.ray 5 false 4) (by decide))
  else if h : actual = ⟨true, true, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path1 3 ⟨true, true, 2⟩ f344_run3 f344_hole3
        (.ray 3 true 4) (by decide))
  else none

/-- At step 4, D0 alternatives entering left-moving blank-state cycles. -/
def f344_d0_closedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p2 4 actual) 6) :=
  if h : actual = ⟨false, false, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path2 4 ⟨false, false, 2⟩ f344_run4 f344_hole4
        (.ray 5 false 12) (by decide))
  else if h : actual = ⟨false, false, 3⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path2 4 ⟨false, false, 3⟩ f344_run4 f344_hole4
        (.ray 5 false 8) (by decide))
  else if h : actual = ⟨true, false, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path2 4 ⟨true, false, 2⟩ f344_run4 f344_hole4
        (.ray 5 false 12) (by decide))
  else if h : actual = ⟨true, false, 3⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path2 4 ⟨true, false, 3⟩ f344_run4 f344_hole4
        (.ray 5 false 8) (by decide))
  else none

/-- At step 5, E0 alternatives entering left-moving blank-state cycles. -/
def f344_e0_closedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p3 5 actual) 6) :=
  if h : actual = ⟨false, false, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path3 5 ⟨false, false, 2⟩ f344_run5 f344_hole5
        (.ray 5 false 28) (by decide))
  else if h : actual = ⟨false, false, 3⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path3 5 ⟨false, false, 3⟩ f344_run5 f344_hole5
        (.ray 5 false 24) (by decide))
  else if h : actual = ⟨false, false, 4⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path3 5 ⟨false, false, 4⟩ f344_run5 f344_hole5
        (.ray 5 false 16) (by decide))
  else if h : actual = ⟨true, false, 2⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path3 5 ⟨true, false, 2⟩ f344_run5 f344_hole5
        (.ray 5 false 28) (by decide))
  else if h : actual = ⟨true, false, 3⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path3 5 ⟨true, false, 3⟩ f344_run5 f344_hole5
        (.ray 5 false 24) (by decide))
  else if h : actual = ⟨true, false, 4⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path3 5 ⟨true, false, 4⟩ f344_run5 f344_hole5
        (.ray 5 false 16) (by decide))
  else none

/-- At step 8, F0 alternatives entering left- or right-moving blank-state cycles. -/
def f344_f0_closedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p5 8 actual) 6) :=
  if h : actual = ⟨false, false, 5⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path5 8 ⟨false, false, 5⟩ f344_run8 f344_hole8
        (.ray 14 false 32) (by decide))
  else if h : actual = ⟨false, true, 4⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path5 8 ⟨false, true, 4⟩ f344_run8 f344_hole8
        (.ray 8 true 48) (by decide))
  else if h : actual = ⟨false, true, 5⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path5 8 ⟨false, true, 5⟩ f344_run8 f344_hole8
        (.ray 8 true 32) (by decide))
  else if h : actual = ⟨true, false, 5⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path5 8 ⟨true, false, 5⟩ f344_run8 f344_hole8
        (.ray 20 false 32) (by decide))
  else if h : actual = ⟨true, true, 4⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path5 8 ⟨true, true, 4⟩ f344_run8 f344_hole8
        (.ray 8 true 48) (by decide))
  else if h : actual = ⟨true, true, 5⟩ then
    some (by
      subst actual
      exact closeByWitness f344_path5 8 ⟨true, true, 5⟩ f344_run8 f344_hole8
        (.ray 8 true 32) (by decide))
  else none

/-- The F344 continuation closes one lasso and twenty blank-ray children. -/
def f344FrontierImproved (h : F344Never) :
    RootedFrontier 7014 f344_p1 :=
  expandOnlyWithClosures f344_path1 3 f344_c0 f344_run3 f344_hole3
    f344_halt_weight3 f344_c0_closedFor
    (expandOnlyWithClosures f344_path2 4 f344_d0 f344_run4 f344_hole4
      f344_halt_weight4 f344_d0_closedFor
      (expandOnlyWithClosures f344_path3 5 f344_e0 f344_run5 f344_hole5
        f344_halt_weight5 f344_e0_closedFor
        (expandOnly f344_path4 6 f344_f1 f344_run6 f344_hole6 f344_halt_weight6
          (expandOnlyWithClosures f344_path5 8 f344_f0 f344_run8 f344_hole8
            f344_halt_weight8 f344_f0_closedFor
            (expandOnly f344_path6 14 f344_e1 f344_run14 f344_hole14 f344_halt_weight14
              (expandOnly f344_path7 33 f344_c1 f344_run33 f344_hole33 f344_halt_weight33
                (expandOnly f344_path8 87 f344_b1 f344_run87 f344_hole87 f344_halt_weight87
                  (RootedFrontier.closed f344_final_path (f344Certificate h)))))))))

/-- Insert the improved F344 frontier into the authenticated Raw0 split. -/
def raw0F344FrontierImproved (h : F344Never) :
    RootedFrontier 7014 raw0 :=
  RootedFrontier.expand raw0_path raw0_knownRun_two raw0_second_hole
    raw0_halt_weight
    (fun mv =>
      if hF344 : mv = f344_a1 then by
        subst mv
        exact f344FrontierImproved h
      else if hClosed : mv ∈ raw0ClosedMoves then
        RootedFrontier.closed (raw0Child_path mv) (raw0ClosedCertificate mv hClosed)
      else
        RootedFrontier.residual (raw0Child_path mv))

def raw0F344ResidualsImproved (h : F344Never) :
    List (List Move × PartialMachine) :=
  residuals (raw0F344FrontierImproved h)

/-- The 200-cylinder frontier loses 21 leaves: one exact lasso and twenty
    blank-ray certificates, leaving 16 untouched A1 residuals plus 163 deeper
    residuals, for 179 total. Each witness is independently checked by Lean. -/
attribute [local reducible] f344_p1 f344_p2 f344_p3 f344_p4 f344_p5 f344_p6 f344_p7 f344_p8 f344_final

theorem raw0F344ResidualsImproved_count (h : F344Never) :
    (raw0F344ResidualsImproved h).length = 179 := by
  change (residuals (raw0F344Graft (f344FrontierImproved h))).length = 179
  rw [raw0F344Graft_count]
  unfold f344FrontierImproved
  repeat first | erw [expandOnlyWithClosures_residual_count] | erw [expandOnly_residual_count]
  erw [closed_residual_count]
  decide +kernel

/-- Every Raw0 completion remains within the weighted bound or one of the
    179 residual cylinders after the lasso and ray refinements. -/
theorem raw0F344FrontierImproved_sound (h : F344Never) :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0F344ResidualsImproved h, compatible e.2 m := by
  intro m hm
  rcases RootedFrontier.sound (raw0F344FrontierImproved h) m hm with hBound |
    ⟨address, q, hopen, hq⟩
  · exact Or.inl hBound
  · exact Or.inr ⟨(address, q),
      by simpa [raw0F344ResidualsImproved] using raw0OpenLeaf_mem_residuals hopen,
      hq⟩

#print axioms f344_c0_loop_certificate
#print axioms raw0F344ResidualsImproved_count
#print axioms raw0F344FrontierImproved_sound

end BB6.Agent50F344GraftExtension
