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
def f344Frontier (h : F344Never) : RootedFrontier 7014 f344_p1 :=
  expandOnly f344_path1 3 f344_c0 f344_run3 f344_hole3 f344_halt_weight3
    (expandOnly f344_path2 4 f344_d0 f344_run4 f344_hole4 f344_halt_weight4
      (expandOnly f344_path3 5 f344_e0 f344_run5 f344_hole5 f344_halt_weight5
        (expandOnly f344_path4 6 f344_f1 f344_run6 f344_hole6 f344_halt_weight6
          (expandOnly f344_path5 8 f344_f0 f344_run8 f344_hole8 f344_halt_weight8
            (expandOnly f344_path6 14 f344_e1 f344_run14 f344_hole14 f344_halt_weight14
              (expandOnly f344_path7 33 f344_c1 f344_run33 f344_hole33 f344_halt_weight33
                (expandOnly f344_path8 87 f344_b1 f344_run87 f344_hole87 f344_halt_weight87
                  (RootedFrontier.closed f344_final_path (f344Certificate h)))))))))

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
  classical
  simp [raw0F344Residuals, raw0F344Frontier, f344Frontier, expandOnly,
    residuals, allMoves, raw0ClosedMoves]
  decide +kernel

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
