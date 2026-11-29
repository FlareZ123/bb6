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

/-- The step-3 off-path assignment C0=0LA closes a four-step lasso. -/
def f344_c0_loop_move : Move := ⟨false, false, 0⟩

def f344_c0_loop_partial : PartialMachine :=
  stepAt f344_p1 3 f344_c0_loop_move

theorem f344_c0_loop_path : RawRootPath f344_c0_loop_partial :=
  stepAt_path f344_path1 3 f344_c0_loop_move f344_run3 f344_hole3

/-- Exact return to the blank configuration after A0=1RB, B0=0LA,
    A1=0RC, C0=0LA. The checker validates the lasso for every completion. -/
def f344_c0_loop_witness : ResidualNonhaltWitness := .lasso 4

theorem f344_c0_loop_witness_ok :
    residualWitnessOK f344_c0_loop_partial f344_c0_loop_witness = true := by
  decide

theorem f344_c0_loop_never :
    ∀ m, compatible f344_c0_loop_partial m → NeverHalts m :=
  residualWitnessOK_sound f344_c0_loop_partial f344_c0_loop_witness
    f344_c0_loop_witness_ok

/-- The loop child is a checked weighted nonhalting leaf at bound 7014. -/
def f344_c0_loop_certificate :
    WeightedTNFCertificate 7014 f344_c0_loop_partial 6 :=
  WeightedTNFCertificate.nonhalt
    (RawRootPath.rootRow f344_c0_loop_path)
    (BB6.Agent50TNFPilot.support6 f344_c0_loop_partial)
    (RawRootPath.noAssignedHalt f344_c0_loop_path)
    f344_c0_loop_never

/-- As in Agent 39's expandOnly, but close one additional, independently
    checked off-path child instead of leaving it as a residual cylinder. -/
def expandOnlyWithLoop {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (hWeight :
      ∀ d ∈ possibleDelays (refine p (readSlot (knownConfig p n)) none) 0,
        d + n + 1 ≤ 7014)
    (loopMove : Move)
    (loopCertificate :
      WeightedTNFCertificate 7014 (stepAt p n loopMove) 6)
    (child : RootedFrontier 7014 (stepAt p n mv)) :
    RootedFrontier 7014 p :=
  RootedFrontier.expand hp (knownRun_getD p n hRun) hHole hWeight
    (fun actual =>
      if h : actual = mv then by
        subst actual
        exact child
      else if hLoop : actual = loopMove then by
        subst actual
        exact RootedFrontier.closed
          (stepAt_path hp n loopMove hRun hHole) loopCertificate
      else
        RootedFrontier.residual (stepAt_path hp n actual hRun hHole))

/-- The F344 continuation now closes C0=0LA at step 3 by its four-step
    lasso, while retaining every other off-path child. -/
def f344FrontierImproved (h : F344Never) :
    RootedFrontier 7014 f344_p1 :=
  expandOnlyWithLoop f344_path1 3 f344_c0 f344_run3 f344_hole3
    f344_halt_weight3 f344_c0_loop_move f344_c0_loop_certificate
    (expandOnly f344_path2 4 f344_d0 f344_run4 f344_hole4 f344_halt_weight4
      (expandOnly f344_path3 5 f344_e0 f344_run5 f344_hole5 f344_halt_weight5
        (expandOnly f344_path4 6 f344_f1 f344_run6 f344_hole6 f344_halt_weight6
          (expandOnly f344_path5 8 f344_f0 f344_run8 f344_hole8 f344_halt_weight8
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

/-- The new lasso removes exactly one of the 184 F344 off-path descendants:
    16 untouched A1 residuals + 183 deeper residuals = 199. -/
theorem raw0F344ResidualsImproved_count (h : F344Never) :
    (raw0F344ResidualsImproved h).length = 199 := by
  simp [raw0F344ResidualsImproved, raw0F344FrontierImproved,
    f344FrontierImproved, expandOnlyWithLoop, expandOnly,
    RootedFrontier.residuals, allMoves, raw0ClosedMoves,
    f344_c0_loop_move]

/-- Every Raw0 completion remains either within the 7014 weighted bound
    or in one of the 199 residual cylinders after the lasso refinement. -/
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

#print axioms f344_c0_loop_never
#print axioms raw0F344ResidualsImproved_count
#print axioms raw0F344FrontierImproved_sound

end BB6.Agent50F344GraftExtension
