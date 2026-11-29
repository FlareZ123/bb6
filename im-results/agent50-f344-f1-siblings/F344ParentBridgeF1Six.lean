import F344ParentBridgeF1Extension
import F1OneLE

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344F1.ParentExtensionSix

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent39F344RootedGraft
open BB6.Agent45Raw0FARPaths
open BB6.Agent47RootZero
open BB6.Agent50F344GraftExtension
open BB6.Agent50TNFPilot
open BB6.Agent34F344ParentIntegration
open BB6.Agent34F344SideSiblings
open BB6.Agent50F344F1.ParentExtension

/-- The independently accepted F1=1LE sibling is distinct from the five
    previously proposed additional closures and the selected F1=0RF path. -/
def new_f1_1LE : Move := ⟨true, false, (4 : Fin 6)⟩

theorem new_f1_1LE_table_eq :
    stepAt f344_p4 6 new_f1_1LE = BB6.Agent50F344F1.F1OneLE.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem new_f1_1LE_weighted :
    ∀ m, compatible (stepAt f344_p4 6 new_f1_1LE) m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent50F344F1.F1OneLE.closed m
    (by simpa [new_f1_1LE_table_eq] using hm)

def new_f1_1LE_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p4 6 new_f1_1LE) 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow
      (stepAt_path f344_path4 6 new_f1_1LE f344_run6 f344_hole6))
    (support6 (stepAt f344_p4 6 new_f1_1LE))
    (RawRootPath.noAssignedHalt
      (stepAt_path f344_path4 6 new_f1_1LE f344_run6 f344_hole6))
    new_f1_1LE_weighted

def f344_f1_closedFor6 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p4 6 actual) 6) :=
  if h : actual = new_f1_1LE then
    some (by subst actual; exact new_f1_1LE_certificate)
  else f344_f1_closedFor5 actual

/-- Check that the additional branch genuinely was open in the previous map. -/
theorem new_f1_1LE_is_new :
    new_f1_1LE ≠ f344_f1 ∧ (f344_f1_closedFor5 new_f1_1LE).isSome = false := by
  decide +kernel

def f344ParentFrontier6 : RootedFrontier 7014 f344_p1 :=
  expandOnlyWithClosures f344_path1 3 f344_c0 f344_run3 f344_hole3
    f344_halt_weight3 c0ClosedFor
    (expandOnlyWithClosures f344_path2 4 f344_d0 f344_run4 f344_hole4
      f344_halt_weight4 d0ClosedFor
      (expandOnlyWithClosures f344_path3 5 f344_e0 f344_run5 f344_hole5
        f344_halt_weight5 e0ClosedFor
        (expandOnlyWithClosures f344_path4 6 f344_f1 f344_run6 f344_hole6
          f344_halt_weight6 f344_f1_closedFor6
          (RootedFrontier.closed f344_path5 f344_p5_certificate))))

def raw0F344ParentFrontier6 : RootedFrontier 7014 raw0 :=
  raw0F344Graft f344ParentFrontier6

def raw0F344ParentResiduals6 : List (List Move × PartialMachine) :=
  residuals raw0F344ParentFrontier6

theorem raw0F344ParentResiduals6_count :
    raw0F344ParentResiduals6.length = 69 := by
  change (residuals (raw0F344Graft f344ParentFrontier6)).length = 69
  rw [raw0F344Graft_count]
  simp only [f344ParentFrontier6, expandOnlyWithClosures_residual_count,
    residuals, List.length_nil]
  decide +kernel

theorem raw0F344ParentFrontier6_sound :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0F344ParentResiduals6, compatible e.2 m := by
  intro m hm
  rcases RootedFrontier.sound raw0F344ParentFrontier6 m hm with hBound |
    ⟨address, q, hopen, hq⟩
  · exact Or.inl hBound
  · exact Or.inr ⟨(address, q),
      by simpa [raw0F344ParentResiduals6] using raw0OpenLeaf_mem_residuals hopen,
      hq⟩

#print axioms new_f1_1LE_table_eq
#print axioms new_f1_1LE_weighted
#print axioms new_f1_1LE_is_new
#print axioms raw0F344ParentResiduals6_count
#print axioms raw0F344ParentFrontier6_sound

end BB6.Agent50F344F1.ParentExtensionSix
