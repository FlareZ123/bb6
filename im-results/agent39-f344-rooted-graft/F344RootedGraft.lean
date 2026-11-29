import RootZeroFARPaths
import TernaryController

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent39F344RootedGraft

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent45Raw0FARPaths
open BB6.Agent47RootZero
open BB6.Agent50TNFPilot

/-- The authenticated Raw0 endpoint is exactly the literal F344 table:
    all eleven ordinary rows agree and D1 is the unique hole. -/
theorem f344_final_eq_literal :
    f344_final = BB6.Agent7F344Controller.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

/-- The external hypothesis is precisely universal nonhalting of every
    total completion of the literal F344 partial table. -/
def F344Never : Prop :=
  ∀ m, compatible BB6.Agent7F344Controller.table m → NeverHalts m

theorem f344_final_never (h : F344Never) :
    ∀ m, compatible f344_final m → NeverHalts m := by
  intro m hm
  exact h m (by simpa [f344_final_eq_literal] using hm)

/-- Ordinary first-hole refinement never introduces an assigned halt. -/
theorem RawRootPath.noAssignedHalt {p : PartialMachine}
    (hp : RawRootPath p) : weightedTNFNoAssignedHalt p := by
  induction hp with
  | root => exact firstOneCylinder_no_assigned_halt
  | @step p n c mv parent hrun hhole ih =>
      exact weightedTNFNoAssignedHalt_refine p (readSlot c) mv ih

/-- Turn a universal F344 completion theorem into the exact weighted
    one-hole certificate consumed by the Raw0 rooted frontier. -/
def f344Certificate (h : F344Never) :
    WeightedTNFCertificate 7014 f344_final 6 :=
  WeightedTNFCertificate.nonhalt
    (RawRootPath.rootRow f344_final_path)
    (BB6.Agent50TNFPilot.support6 f344_final)
    (RawRootPath.noAssignedHalt f344_final_path)
    (f344_final_never h)

theorem f344_leaf_cover (h : F344Never) :
    ∀ m, compatible f344_final m → WeightedBound 7014 m :=
  (f344Certificate h).sound

/-- Expand exactly one ordinary child along the authenticated F344 path.
    Every other ordinary move is retained as its own residual cylinder. -/
def expandOnly {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (hWeight :
      ∀ d ∈ possibleDelays (refine p (readSlot (knownConfig p n)) none) 0,
        d + n + 1 ≤ 7014)
    (child : RootedFrontier 7014 (stepAt p n mv)) :
    RootedFrontier 7014 p :=
  RootedFrontier.expand hp (knownRun_getD p n hRun) hHole hWeight
    (fun actual =>
      if h : actual = mv then by
        subst actual
        exact child
      else
        RootedFrontier.residual (stepAt_path hp n actual hRun hHole))

/-- Count the selected continuation and the unclosed siblings separately.
    The proof-dependent certificates never occur in this arithmetic. -/
theorem sumBranchCounts (xs : List Move) (pick closed : Move → Bool) (k : Nat) :
    (xs.map (fun a => if pick a then k else if closed a then 0 else 1)).sum =
      xs.countP pick * k + xs.countP (fun a => !pick a && !closed a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : pick a <;> cases hc : closed a <;>
      simp [hp, hc, ih, Nat.add_mul] <;> omega

/-- A closed leaf contributes no residual, regardless of its certificate. -/
theorem closed_residual_count {p : PartialMachine} (hp : RawRootPath p)
    (cert : WeightedTNFCertificate 7014 p 6) :
    (residuals (RootedFrontier.closed hp cert)).length = 0 := rfl

/-- Count a one-child refinement structurally, without unfolding or evaluating
    the continuation's proof-carrying frontier. -/
theorem expandOnly_residual_count {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (hWeight :
      ∀ d ∈ possibleDelays (refine p (readSlot (knownConfig p n)) none) 0,
        d + n + 1 ≤ 7014)
    (child : RootedFrontier 7014 (stepAt p n mv)) :
    (residuals (expandOnly hp n mv hRun hHole hWeight child)).length =
      allMoves.countP (fun a => decide (a = mv)) * (residuals child).length +
      allMoves.countP (fun a => !decide (a = mv)) := by
  calc
    _ = (allMoves.map (fun a => if decide (a = mv) then
      (residuals child).length else if false then 0 else 1)).sum := by
      simp only [expandOnly, residuals, List.length_flatMap, List.length_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases h : a = mv
      · subst a
        simp <;> rfl
      · simp [h, residuals]
    _ = _ := by
      rw [sumBranchCounts]
      simp

/-- Specialize the structural count to one selected child and 23 open siblings.
    The child-count hypothesis removes all proof-bearing data before arithmetic. -/
theorem expandOnly_residual_count_add
    {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (hWeight :
      ∀ d ∈ possibleDelays (refine p (readSlot (knownConfig p n)) none) 0,
        d + n + 1 ≤ 7014)
    (child : RootedFrontier 7014 (stepAt p n mv))
    (k r : Nat)
    (hChild : (residuals child).length = k)
    (hSelected : allMoves.countP (fun a => decide (a = mv)) = 1)
    (hOther : allMoves.countP (fun a => !decide (a = mv)) = r) :
    (residuals (expandOnly hp n mv hRun hHole hWeight child)).length = k + r := by
  rw [expandOnly_residual_count, hChild, hSelected, hOther]
  omega

theorem f344_halt_weight3 :
    ∀ d ∈ possibleDelays (refine f344_p1
      (readSlot (knownConfig f344_p1 3)) none) 0, d + 3 + 1 ≤ 7014 :=
  weightOK_sound f344_p1 (readSlot (knownConfig f344_p1 3)) 3 7014 (by decide)

theorem f344_halt_weight4 :
    ∀ d ∈ possibleDelays (refine f344_p2
      (readSlot (knownConfig f344_p2 4)) none) 0, d + 4 + 1 ≤ 7014 :=
  weightOK_sound f344_p2 (readSlot (knownConfig f344_p2 4)) 4 7014 (by decide)

theorem f344_halt_weight5 :
    ∀ d ∈ possibleDelays (refine f344_p3
      (readSlot (knownConfig f344_p3 5)) none) 0, d + 5 + 1 ≤ 7014 :=
  weightOK_sound f344_p3 (readSlot (knownConfig f344_p3 5)) 5 7014 (by decide)

theorem f344_halt_weight6 :
    ∀ d ∈ possibleDelays (refine f344_p4
      (readSlot (knownConfig f344_p4 6)) none) 0, d + 6 + 1 ≤ 7014 :=
  weightOK_sound f344_p4 (readSlot (knownConfig f344_p4 6)) 6 7014 (by decide)

theorem f344_halt_weight8 :
    ∀ d ∈ possibleDelays (refine f344_p5
      (readSlot (knownConfig f344_p5 8)) none) 0, d + 8 + 1 ≤ 7014 :=
  weightOK_sound f344_p5 (readSlot (knownConfig f344_p5 8)) 8 7014 (by decide)

theorem f344_halt_weight14 :
    ∀ d ∈ possibleDelays (refine f344_p6
      (readSlot (knownConfig f344_p6 14)) none) 0, d + 14 + 1 ≤ 7014 :=
  weightOK_sound f344_p6 (readSlot (knownConfig f344_p6 14)) 14 7014 (by decide)

theorem f344_halt_weight33 :
    ∀ d ∈ possibleDelays (refine f344_p7
      (readSlot (knownConfig f344_p7 33)) none) 0, d + 33 + 1 ≤ 7014 :=
  weightOK_sound f344_p7 (readSlot (knownConfig f344_p7 33)) 33 7014 (by decide)

theorem f344_halt_weight87 :
    ∀ d ∈ possibleDelays (refine f344_p8
      (readSlot (knownConfig f344_p8 87)) none) 0, d + 87 + 1 ≤ 7014 :=
  weightOK_sound f344_p8 (readSlot (knownConfig f344_p8 87)) 87 7014 (by decide)

/-- The eight remaining first-hole expansions after the already accepted
    Raw0→A1 edge. Their off-path children remain explicit residuals. -/
def f344FrontierFromLeaf (leaf : RootedFrontier 7014 f344_final) :
    RootedFrontier 7014 f344_p1 :=
  expandOnly f344_path1 3 f344_c0 f344_run3 f344_hole3 f344_halt_weight3
    (expandOnly f344_path2 4 f344_d0 f344_run4 f344_hole4 f344_halt_weight4
      (expandOnly f344_path3 5 f344_e0 f344_run5 f344_hole5 f344_halt_weight5
        (expandOnly f344_path4 6 f344_f1 f344_run6 f344_hole6 f344_halt_weight6
          (expandOnly f344_path5 8 f344_f0 f344_run8 f344_hole8 f344_halt_weight8
            (expandOnly f344_path6 14 f344_e1 f344_run14 f344_hole14 f344_halt_weight14
              (expandOnly f344_path7 33 f344_c1 f344_run33 f344_hole33 f344_halt_weight33
                (expandOnly f344_path8 87 f344_b1 f344_run87 f344_hole87 f344_halt_weight87
                  leaf))))))))

def f344Frontier (h : F344Never) : RootedFrontier 7014 f344_p1 :=
  f344FrontierFromLeaf (RootedFrontier.closed f344_final_path (f344Certificate h))

/-- The exact 184-residual path shape is independent of the proof carried by
    its terminal closed leaf. -/
theorem f344FrontierFromLeaf_count (leaf : RootedFrontier 7014 f344_final)
    (hLeaf : (residuals leaf).length = 0) :
    (residuals (f344FrontierFromLeaf leaf)).length = 184 := by
  let c87 := expandOnly f344_path8 87 f344_b1 f344_run87 f344_hole87 f344_halt_weight87 leaf
  have hc87 : (residuals c87).length = 23 := by
    exact expandOnly_residual_count_add f344_path8 87 f344_b1 f344_run87 f344_hole87
      f344_halt_weight87 leaf 0 23 hLeaf (by decide +kernel) (by decide +kernel)
  let c33 := expandOnly f344_path7 33 f344_c1 f344_run33 f344_hole33 f344_halt_weight33 c87
  have hc33 : (residuals c33).length = 46 := by
    exact expandOnly_residual_count_add f344_path7 33 f344_c1 f344_run33 f344_hole33
      f344_halt_weight33 c87 23 23 hc87 (by decide +kernel) (by decide +kernel)
  let c14 := expandOnly f344_path6 14 f344_e1 f344_run14 f344_hole14 f344_halt_weight14 c33
  have hc14 : (residuals c14).length = 69 := by
    exact expandOnly_residual_count_add f344_path6 14 f344_e1 f344_run14 f344_hole14
      f344_halt_weight14 c33 46 23 hc33 (by decide +kernel) (by decide +kernel)
  let c8 := expandOnly f344_path5 8 f344_f0 f344_run8 f344_hole8 f344_halt_weight8 c14
  have hc8 : (residuals c8).length = 92 := by
    exact expandOnly_residual_count_add f344_path5 8 f344_f0 f344_run8 f344_hole8
      f344_halt_weight8 c14 69 23 hc14 (by decide +kernel) (by decide +kernel)
  let c6 := expandOnly f344_path4 6 f344_f1 f344_run6 f344_hole6 f344_halt_weight6 c8
  have hc6 : (residuals c6).length = 115 := by
    exact expandOnly_residual_count_add f344_path4 6 f344_f1 f344_run6 f344_hole6
      f344_halt_weight6 c8 92 23 hc8 (by decide +kernel) (by decide +kernel)
  let c5 := expandOnly f344_path3 5 f344_e0 f344_run5 f344_hole5 f344_halt_weight5 c6
  have hc5 : (residuals c5).length = 138 := by
    exact expandOnly_residual_count_add f344_path3 5 f344_e0 f344_run5 f344_hole5
      f344_halt_weight5 c6 115 23 hc6 (by decide +kernel) (by decide +kernel)
  let c4 := expandOnly f344_path2 4 f344_d0 f344_run4 f344_hole4 f344_halt_weight4 c5
  have hc4 : (residuals c4).length = 161 := by
    exact expandOnly_residual_count_add f344_path2 4 f344_d0 f344_run4 f344_hole4
      f344_halt_weight4 c5 138 23 hc5 (by decide +kernel) (by decide +kernel)
  let c3 := expandOnly f344_path1 3 f344_c0 f344_run3 f344_hole3 f344_halt_weight3 c4
  have hc3 : (residuals c3).length = 184 := by
    exact expandOnly_residual_count_add f344_path1 3 f344_c0 f344_run3 f344_hole3
      f344_halt_weight3 c4 161 23 hc4 (by decide +kernel) (by decide +kernel)
  change (residuals c3).length = 184
  exact hc3

/-- Shared count lemma for any replacement of the authenticated Raw0 A1 child.
    Its count is the selected child's count plus the sixteen open siblings. -/
def raw0F344Graft (child : RootedFrontier 7014 f344_p1) : RootedFrontier 7014 raw0 :=
  RootedFrontier.expand raw0_path raw0_knownRun_two raw0_second_hole
    raw0_halt_weight
    (fun mv =>
      if hF344 : mv = f344_a1 then by
        subst mv
        exact child
      else if hClosed : mv ∈ raw0ClosedMoves then
        RootedFrontier.closed (raw0Child_path mv) (raw0ClosedCertificate mv hClosed)
      else
        RootedFrontier.residual (raw0Child_path mv))

theorem raw0F344Graft_count (child : RootedFrontier 7014 f344_p1) :
    (residuals (raw0F344Graft child)).length = (residuals child).length + 16 := by
  calc
    _ = (allMoves.map (fun mv => if decide (mv = f344_a1) then
      (residuals child).length else
      if decide (mv ∈ raw0ClosedMoves) then 0 else 1)).sum := by
      simp only [raw0F344Graft, residuals, List.length_flatMap, List.length_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro mv _
      by_cases hF : mv = f344_a1
      · subst mv
        simp <;> rfl
      · by_cases hC : mv ∈ raw0ClosedMoves <;> simp [hF, hC, residuals]
    _ = _ := by
      rw [sumBranchCounts]
      have h1 : allMoves.countP (fun a => decide (a = f344_a1)) = 1 := by decide +kernel
      have h2 : allMoves.countP (fun a => !decide (a = f344_a1) && !decide (a ∈ raw0ClosedMoves)) = 16 := by decide +kernel
      rw [h1, h2, Nat.one_mul]

/-- The F344 graft is inserted into the existing Raw0 split. The seven
    previously certified children stay closed; the other sixteen off-path
    A1 children stay residual, and F344 is replaced by its deeper frontier. -/
def raw0F344Frontier (h : F344Never) : RootedFrontier 7014 raw0 :=
  RootedFrontier.expand raw0_path raw0_knownRun_two raw0_second_hole
    raw0_halt_weight
    (fun mv =>
      if hF344 : mv = f344_a1 then by
        subst mv
        exact f344Frontier h
      else if hClosed : mv ∈ raw0ClosedMoves then
        RootedFrontier.closed (raw0Child_path mv) (raw0ClosedCertificate mv hClosed)
      else
        RootedFrontier.residual (raw0Child_path mv))

def raw0F344Residuals (h : F344Never) :
    List (List Move × PartialMachine) :=
  residuals (raw0F344Frontier h)

/-- One F344 descendant is now closed. The 16 untouched A1 residuals and
    184 off-path descendants are retained: exactly 200 residual cylinders. -/
theorem raw0F344Residuals_count (h : F344Never) :
    (raw0F344Residuals h).length = 200 := by
  change (residuals (raw0F344Graft
    (f344FrontierFromLeaf (RootedFrontier.closed f344_final_path (f344Certificate h))))).length = 200
  have hLeaf :
      (residuals (RootedFrontier.closed f344_final_path (f344Certificate h))).length = 0 :=
    closed_residual_count _ _
  have hFrontier :
      (residuals (f344FrontierFromLeaf
        (RootedFrontier.closed f344_final_path (f344Certificate h)))).length = 184 :=
    f344FrontierFromLeaf_count _ hLeaf
  rw [raw0F344Graft_count, hFrontier]
  omega

/-- Every completion of Raw0 is either within the 7014 weighted bound or
    belongs to one of the exact residual cylinders after the F344 graft. -/
theorem raw0F344Frontier_sound (h : F344Never) :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0F344Residuals h, compatible e.2 m := by
  intro m hm
  rcases RootedFrontier.sound (raw0F344Frontier h) m hm with hBound |
    ⟨address, q, hopen, hq⟩
  · exact Or.inl hBound
  · exact Or.inr ⟨(address, q),
      by simpa [raw0F344Residuals] using raw0OpenLeaf_mem_residuals hopen,
      hq⟩

#print axioms f344_final_eq_literal
#print axioms f344_leaf_cover
#print axioms raw0F344Residuals_count
#print axioms raw0F344Frontier_sound

end BB6.Agent39F344RootedGraft
