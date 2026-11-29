import F344ParentBridge
import F1ZeroLC
import F1ZeroLD
import F1ZeroRD
import F1OneLD
import F1OneRE

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344F1.ParentExtension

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

/-- Five newly source-accepted children of the exact F344 step-6 F1 hole.
    The actual 0RF child remains the distinguished continuation to p5; 0LF,
    0LE, 0LA and 0RA are already handled by the existing parent bridge. -/
def new_f1_0LC : Move := ⟨false, false, (2 : Fin 6)⟩
def new_f1_0LD : Move := ⟨false, false, (3 : Fin 6)⟩
def new_f1_0RD : Move := ⟨false, true, (3 : Fin 6)⟩
def new_f1_1LD : Move := ⟨true, false, (3 : Fin 6)⟩
def new_f1_1RE : Move := ⟨true, true, (4 : Fin 6)⟩

theorem new_f1_0LC_table_eq :
    stepAt f344_p4 6 new_f1_0LC = BB6.Agent50F344F1.ZeroLC.F1ZeroLC.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem new_f1_0LD_table_eq :
    stepAt f344_p4 6 new_f1_0LD = BB6.Agent50F344F1.ZeroLD.F1ZeroLD.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem new_f1_0RD_table_eq :
    stepAt f344_p4 6 new_f1_0RD = BB6.Agent50F344F1.ZeroRD.F1ZeroRD.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem new_f1_1LD_table_eq :
    stepAt f344_p4 6 new_f1_1LD = BB6.Agent50F344F1.OneLD.F1OneLD.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem new_f1_1RE_table_eq :
    stepAt f344_p4 6 new_f1_1RE = BB6.Agent50F344F1.OneRE.F1OneRE.table := by
  apply BB6.Agent31FourHoleRoster.sameTable_sound
  decide +kernel

theorem new_f1_0LC_weighted :
    ∀ m, compatible (stepAt f344_p4 6 new_f1_0LC) m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent50F344F1.ZeroLC.F1ZeroLC.closed m
    (by simpa [new_f1_0LC_table_eq] using hm)

theorem new_f1_0LD_weighted :
    ∀ m, compatible (stepAt f344_p4 6 new_f1_0LD) m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent50F344F1.ZeroLD.F1ZeroLD.closed m
    (by simpa [new_f1_0LD_table_eq] using hm)

theorem new_f1_0RD_weighted :
    ∀ m, compatible (stepAt f344_p4 6 new_f1_0RD) m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent50F344F1.ZeroRD.F1ZeroRD.closed m
    (by simpa [new_f1_0RD_table_eq] using hm)

theorem new_f1_1LD_weighted :
    ∀ m, compatible (stepAt f344_p4 6 new_f1_1LD) m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent50F344F1.OneLD.F1OneLD.closed m
    (by simpa [new_f1_1LD_table_eq] using hm)

theorem new_f1_1RE_weighted :
    ∀ m, compatible (stepAt f344_p4 6 new_f1_1RE) m → WeightedBound 7014 m := by
  intro m hm
  exact BB6.Agent50F344F1.OneRE.F1OneRE.closed m
    (by simpa [new_f1_1RE_table_eq] using hm)

/-- Convert each child Cover into the same weighted TNF leaf certificate
    consumed by the authenticated Raw0 rooted frontier. -/
def new_f1_0LC_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p4 6 new_f1_0LC) 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow
      (stepAt_path f344_path4 6 new_f1_0LC f344_run6 f344_hole6))
    (support6 (stepAt f344_p4 6 new_f1_0LC))
    (RawRootPath.noAssignedHalt
      (stepAt_path f344_path4 6 new_f1_0LC f344_run6 f344_hole6))
    new_f1_0LC_weighted

def new_f1_0LD_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p4 6 new_f1_0LD) 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow
      (stepAt_path f344_path4 6 new_f1_0LD f344_run6 f344_hole6))
    (support6 (stepAt f344_p4 6 new_f1_0LD))
    (RawRootPath.noAssignedHalt
      (stepAt_path f344_path4 6 new_f1_0LD f344_run6 f344_hole6))
    new_f1_0LD_weighted

def new_f1_0RD_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p4 6 new_f1_0RD) 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow
      (stepAt_path f344_path4 6 new_f1_0RD f344_run6 f344_hole6))
    (support6 (stepAt f344_p4 6 new_f1_0RD))
    (RawRootPath.noAssignedHalt
      (stepAt_path f344_path4 6 new_f1_0RD f344_run6 f344_hole6))
    new_f1_0RD_weighted

def new_f1_1LD_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p4 6 new_f1_1LD) 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow
      (stepAt_path f344_path4 6 new_f1_1LD f344_run6 f344_hole6))
    (support6 (stepAt f344_p4 6 new_f1_1LD))
    (RawRootPath.noAssignedHalt
      (stepAt_path f344_path4 6 new_f1_1LD f344_run6 f344_hole6))
    new_f1_1LD_weighted

def new_f1_1RE_certificate :
    WeightedTNFCertificate 7014 (stepAt f344_p4 6 new_f1_1RE) 6 :=
  WeightedTNFCertificate.weightedLeaf
    (RawRootPath.rootRow
      (stepAt_path f344_path4 6 new_f1_1RE f344_run6 f344_hole6))
    (support6 (stepAt f344_p4 6 new_f1_1RE))
    (RawRootPath.noAssignedHalt
      (stepAt_path f344_path4 6 new_f1_1RE f344_run6 f344_hole6))
    new_f1_1RE_weighted

/-- Extend the previously checked F1 sibling closure map by five independent
    source-accepted children. The 0RF distinguished branch still descends to p5. -/
def f344_f1_closedFor5 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p4 6 actual) 6) :=
  if h : actual = new_f1_0LC then
    some (by subst actual; exact new_f1_0LC_certificate)
  else if h : actual = new_f1_0LD then
    some (by subst actual; exact new_f1_0LD_certificate)
  else if h : actual = new_f1_0RD then
    some (by subst actual; exact new_f1_0RD_certificate)
  else if h : actual = new_f1_1LD then
    some (by subst actual; exact new_f1_1LD_certificate)
  else if h : actual = new_f1_1RE then
    some (by subst actual; exact new_f1_1RE_certificate)
  else
    f344_f1_closedFor actual

/-- F344's four authenticated first-hole expansions, now with five more
    source-accepted F1 children closed at the step-6 split. -/
def f344ParentFrontier5 : RootedFrontier 7014 f344_p1 :=
  expandOnlyWithClosures f344_path1 3 f344_c0 f344_run3 f344_hole3
    f344_halt_weight3 c0ClosedFor
    (expandOnlyWithClosures f344_path2 4 f344_d0 f344_run4 f344_hole4
      f344_halt_weight4 d0ClosedFor
      (expandOnlyWithClosures f344_path3 5 f344_e0 f344_run5 f344_hole5
        f344_halt_weight5 e0ClosedFor
        (expandOnlyWithClosures f344_path4 6 f344_f1 f344_run6 f344_hole6
          f344_halt_weight6 f344_f1_closedFor5
          (RootedFrontier.closed f344_path5 f344_p5_certificate))))

/-- Replace the selected Raw0 F344 child with the expanded F1 frontier. -/
def raw0F344ParentFrontier5 : RootedFrontier 7014 raw0 :=
  raw0F344Graft f344ParentFrontier5

def raw0F344ParentResiduals5 : List (List Move × PartialMachine) :=
  residuals raw0F344ParentFrontier5

/-- Five additional F1 sibling cylinders are removed from the previous
    75-cylinder Raw0 frontier; all other residual cylinders remain explicit. -/
theorem raw0F344ParentResiduals5_count :
    raw0F344ParentResiduals5.length = 70 := by
  change (residuals (raw0F344Graft f344ParentFrontier5)).length = 70
  rw [raw0F344Graft_count]
  simp only [f344ParentFrontier5, expandOnlyWithClosures_residual_count,
    residuals, List.length_nil]
  decide +kernel

/-- Every Raw0 completion is now weighted-good or lies in one of the exact
    70 residual cylinders after integrating the five F1 sibling Covers. -/
theorem raw0F344ParentFrontier5_sound :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0F344ParentResiduals5, compatible e.2 m := by
  intro m hm
  rcases RootedFrontier.sound raw0F344ParentFrontier5 m hm with hBound |
    ⟨address, q, hopen, hq⟩
  · exact Or.inl hBound
  · exact Or.inr ⟨(address, q),
      by simpa [raw0F344ParentResiduals5] using raw0OpenLeaf_mem_residuals hopen,
      hq⟩

#print axioms new_f1_0LC_weighted
#print axioms new_f1_0LD_weighted
#print axioms new_f1_0RD_weighted
#print axioms new_f1_1LD_weighted
#print axioms new_f1_1RE_weighted
#print axioms raw0F344ParentResiduals5_count
#print axioms raw0F344ParentFrontier5_sound

end BB6.Agent50F344F1.ParentExtension
