import F344DeepJoin
import F0Join
import F1LF
import F1LE
import F344RootedGraft
import F344RootedGraftExtension
import F344SideSiblings

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent34F344ParentIntegration

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent45Raw0FARPaths
open BB6.Agent47RootZero
open BB6.Agent39F344RootedGraft
open BB6.Agent50F344GraftExtension
open BB6.Agent50TNFPilot
open BB6.Agent34F344SideSiblings

/-- The F344 deep-parent's selected E1=0LB table is exactly the E1 branch
    used as the sole premise of Agent34's E1/F0 conditional parent joins. -/
theorem p7_table_eq_e1 :
    BB6.Agent50F344DeepParent.p7 =
      BB6.Agent34F344E1.e1Table ⟨false,false,1⟩ := by
  funext s
  rcases s with ⟨q,b⟩
  cases q <;> cases b <;> rfl

/-- Transport the accepted F344 p7 bound to the E1Join premise. -/
theorem p7_bound_as_e1 : BB6.Agent34F344E1.Join.P7Bound := by
  intro m hm
  have hp : compatible BB6.Agent50F344DeepParent.p7 m := by
    rw [← p7_table_eq_e1]
    exact hm
  exact BB6.Agent50F344DeepJoin.p7_bound m hp

/-- The full five-hole Raw0 p5 parent has no residuals at weighted bound 7014. -/
theorem p5_bound :
    ∀ m, compatible BB6.Agent34F344F0.Join.p5 m → WeightedBound 7014 m :=
  BB6.Agent34F344F0.Join.p5_of_p7 p7_bound_as_e1

/-- The F0Join table is exactly the authenticated Raw0 path table at step 8. -/
theorem p5_table_eq_f344 :
    BB6.Agent34F344F0.Join.p5 = f344_p5 := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem f344_p5_weighted :
    ∀ m, compatible f344_p5 m → WeightedBound 7014 m := by
  intro m hm
  exact p5_bound m (by simpa [p5_table_eq_f344] using hm)

/-- A weighted leaf closes the complete five-hole p5 cylinder. -/
def f344_p5_certificate : WeightedTNFCertificate 7014 f344_p5 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow f344_path5)
    (support6 f344_p5)
    (RawRootPath.noAssignedHalt f344_path5)
    f344_p5_weighted

/-- Exact first-hole children F1=0LF and F1=0LE on the authenticated Raw0 path. -/
def f344_f1lf_move : Move := ⟨false, false, (5 : Fin 6)⟩
def f344_f1le_move : Move := ⟨false, false, (4 : Fin 6)⟩
def f344_f1lf_table : PartialMachine := stepAt f344_p4 6 f344_f1lf_move
def f344_f1le_table : PartialMachine := stepAt f344_p4 6 f344_f1le_move
theorem f344_f1lf_path : RawRootPath f344_f1lf_table :=
  stepAt_path f344_path4 6 f344_f1lf_move f344_run6 f344_hole6
theorem f344_f1le_path : RawRootPath f344_f1le_table :=
  stepAt_path f344_path4 6 f344_f1le_move f344_run6 f344_hole6

theorem f344_f1lf_table_eq :
    BB6.Agent34F344F1.F1LF.table = f344_f1lf_table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel
theorem f344_f1le_table_eq :
    BB6.Agent34F344F1.LE.F1LE.table = f344_f1le_table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem f344_f1lf_weighted :
    ∀ m, compatible f344_f1lf_table m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent34F344F1.F1LF.closed m
    (by simpa [f344_f1lf_table_eq] using hm)
theorem f344_f1le_weighted :
    ∀ m, compatible f344_f1le_table m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent34F344F1.LE.F1LE.closed m
    (by simpa [f344_f1le_table_eq] using hm)

def f344_f1lf_certificate : WeightedTNFCertificate 7014 f344_f1lf_table 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow f344_f1lf_path)
    (support6 f344_f1lf_table)
    (RawRootPath.noAssignedHalt f344_f1lf_path)
    f344_f1lf_weighted
def f344_f1le_certificate : WeightedTNFCertificate 7014 f344_f1le_table 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow f344_f1le_path)
    (support6 f344_f1le_table)
    (RawRootPath.noAssignedHalt f344_f1le_path)
    f344_f1le_weighted

def f344_f1_closedFor (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p4 6 actual) 6) :=
  if h : actual = f344_f1lf_move then
    some (by subst actual; exact f344_f1lf_certificate)
  else if h : actual = f344_f1le_move then
    some (by subst actual; exact f344_f1le_certificate)
  else f1ClosedFor actual

/-- Keep checked C0/D0/E0 off-path closures, close F1=0LF/0LE, and close
    the selected F1=0RF branch at its complete five-hole F0 parent. -/
def f344ParentFrontier : RootedFrontier 7014 f344_p1 :=
  expandOnlyWithClosures f344_path1 3 f344_c0 f344_run3 f344_hole3
    f344_halt_weight3 c0ClosedFor
    (expandOnlyWithClosures f344_path2 4 f344_d0 f344_run4 f344_hole4
      f344_halt_weight4 d0ClosedFor
      (expandOnlyWithClosures f344_path3 5 f344_e0 f344_run5 f344_hole5
        f344_halt_weight5 e0ClosedFor
        (expandOnlyWithClosures f344_path4 6 f344_f1 f344_run6 f344_hole6
          f344_halt_weight6 f344_f1_closedFor
          (RootedFrontier.closed f344_path5 f344_p5_certificate))))

/-- Replace the entire selected F344 branch of the Raw0 split with the
    five-hole weighted parent certificate. -/
def raw0F344ParentFrontier : RootedFrontier 7014 raw0 :=
  RootedFrontier.expand raw0_path raw0_knownRun_two raw0_second_hole
    raw0_halt_weight
    (fun mv =>
      if hF344 : mv = f344_a1 then by
        subst mv
        exact f344ParentFrontier
      else if hClosed : mv ∈ raw0ClosedMoves then
        RootedFrontier.closed (raw0Child_path mv) (raw0ClosedCertificate mv hClosed)
      else
        RootedFrontier.residual (raw0Child_path mv))

def raw0F344ParentResiduals : List (List Move × PartialMachine) :=
  residuals raw0F344ParentFrontier

/-- The parent closure leaves 16 untouched A1 cylinders and 59 off-path
    cylinders from the four refinements: 75 in total. -/
theorem raw0F344ParentResiduals_count :
    raw0F344ParentResiduals.length = 75 := by
  classical
  simp [raw0F344ParentResiduals, raw0F344ParentFrontier, f344ParentFrontier,
    expandOnlyWithClosures, expandOnly, f344_c0_closedFor,
    f344_d0_closedFor, f344_e0_closedFor, f344_f1_closedFor,
    c0ClosedFor, d0ClosedFor, e0ClosedFor, f1ClosedFor,
    c0_0LB, c0_0RA, c0_0RB, c0_1LB, c0_1RA, c0_1RB,
    d0_0LA, d0_0LB, d0_0RA, d0_1LB, d0_1RA,
    e0_0LA, e0_0LB, e0_1LB, f1_0LA, f1_0RA,
    f344_f1lf_move, f344_f1le_move, residuals, allMoves, raw0ClosedMoves] <;>
    decide +kernel

/-- Every completion of Raw0 is weighted-good or lies in one of the exact
    75 residual cylinders after the p5/F1 sibling grafts. -/
theorem raw0F344ParentFrontier_sound :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0F344ParentResiduals, compatible e.2 m := by
  intro m hm
  rcases RootedFrontier.sound raw0F344ParentFrontier m hm with hBound |
    ⟨address, q, hopen, hq⟩
  · exact Or.inl hBound
  · exact Or.inr ⟨(address, q),
      by simpa [raw0F344ParentResiduals] using raw0OpenLeaf_mem_residuals hopen,
      hq⟩

#print axioms BB6.Agent34F344E1.Join.p6_bound
#print axioms BB6.Agent34F344F0.Join.p5_bound
#print axioms BB6.Agent34F344F0.Join.p5_of_p7
#print axioms BB6.Agent50F344DeepJoin.p7_bound
#print axioms BB6.Agent34F344F1.F1LF.closed
#print axioms BB6.Agent34F344F1.LE.F1LE.closed
#print axioms p7_table_eq_e1
#print axioms p7_bound_as_e1
#print axioms p5_bound
#print axioms p5_table_eq_f344
#print axioms f344_p5_weighted
#print axioms f344_f1lf_table_eq
#print axioms f344_f1le_table_eq
#print axioms f344_f1lf_weighted
#print axioms f344_f1le_weighted
#print axioms raw0F344ParentResiduals_count
#print axioms raw0F344ParentFrontier_sound

end BB6.Agent34F344ParentIntegration
