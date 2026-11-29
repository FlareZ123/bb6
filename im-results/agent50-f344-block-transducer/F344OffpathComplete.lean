import F344RootedGraftExtension
import F344OffpathSweep

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344OffpathComplete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster BB6.Agent39F344RootedGraft BB6.Agent45Raw0FARPaths
open BB6.Agent47RootZero BB6.Agent50TNFPilot BB6.Agent50F344GraftExtension
open BB6Coverage.Agent50SideCycle

def closeSide {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none)
    (entry period : Nat) (right : Bool) (boundary : Int)
    (hpos : 0 < period)
    (hok : fastSideCycleCheck (stepAt p n mv) entry period right boundary = true) :
    WeightedTNFCertificate 7014 (stepAt p n mv) 6 :=
  WeightedTNFCertificate.nonhalt
    (RawRootPath.rootRow (stepAt_path hp n mv hRun hHole))
    (BB6.Agent50TNFPilot.support6 _)
    (RawRootPath.noAssignedHalt (stepAt_path hp n mv hRun hHole))
    (fastSideCycleCheck_sound _ _ _ _ _ hpos hok)

def closeSweep (v : BB6.Agent50F344OffpathSweep.Variant) :
    WeightedTNFCertificate 7014 (stepAt f344_p7 33 (BB6.Agent50F344OffpathSweep.mvC1 v)) 6 := by
  have hp := stepAt_path f344_path7 33 (BB6.Agent50F344OffpathSweep.mvC1 v) f344_run33 f344_hole33
  refine WeightedTNFCertificate.nonhalt (RawRootPath.rootRow hp) (BB6.Agent50TNFPilot.support6 _) (RawRootPath.noAssignedHalt hp) ?_
  have heq : stepAt f344_p7 33 (BB6.Agent50F344OffpathSweep.mvC1 v) =
      BB6.Agent50F344OffpathSweep.table v := by
    cases v <;> apply sameTable_sound <;> decide
  rw [heq]
  exact BB6.Agent50F344OffpathSweep.never v

def close_c0 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p1 3 actual) 6) :=
  if h : actual = ⟨false, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path1 3 ⟨false, false, 1⟩ f344_run3 f344_hole3
        0 5 false (1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path1 3 ⟨false, true, 0⟩ f344_run3 f344_hole3
        0 4 true (0) (by decide) (by decide))
  else if h : actual = ⟨false, true, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path1 3 ⟨false, true, 1⟩ f344_run3 f344_hole3
        0 5 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path1 3 ⟨true, false, 1⟩ f344_run3 f344_hole3
        0 5 false (1) (by decide) (by decide))
  else if h : actual = ⟨true, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path1 3 ⟨true, true, 0⟩ f344_run3 f344_hole3
        0 4 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, true, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path1 3 ⟨true, true, 1⟩ f344_run3 f344_hole3
        1 3 true (0) (by decide) (by decide))
  else f344_c0_closedFor actual

def close_d0 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p2 4 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path2 4 ⟨false, false, 0⟩ f344_run4 f344_hole4
        0 5 false (1) (by decide) (by decide))
  else if h : actual = ⟨false, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path2 4 ⟨false, false, 1⟩ f344_run4 f344_hole4
        0 6 false (1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path2 4 ⟨false, true, 0⟩ f344_run4 f344_hole4
        2 3 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path2 4 ⟨true, false, 1⟩ f344_run4 f344_hole4
        0 6 false (1) (by decide) (by decide))
  else if h : actual = ⟨true, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path2 4 ⟨true, true, 0⟩ f344_run4 f344_hole4
        2 3 true (0) (by decide) (by decide))
  else f344_d0_closedFor actual

def close_e0 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p3 5 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path3 5 ⟨false, false, 0⟩ f344_run5 f344_hole5
        0 6 false (1) (by decide) (by decide))
  else if h : actual = ⟨false, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path3 5 ⟨false, false, 1⟩ f344_run5 f344_hole5
        0 7 false (1) (by decide) (by decide))
  else if h : actual = ⟨true, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path3 5 ⟨true, false, 1⟩ f344_run5 f344_hole5
        0 7 false (1) (by decide) (by decide))
  else f344_e0_closedFor actual

def close_f1 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p4 6 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path4 6 ⟨false, false, 0⟩ f344_run6 f344_hole6
        2 5 false (1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path4 6 ⟨false, true, 0⟩ f344_run6 f344_hole6
        2 5 true (-1) (by decide) (by decide))
  else none

def close_f0 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p5 8 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨false, false, 0⟩ f344_run8 f344_hole8
        0 9 true (-1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨false, true, 0⟩ f344_run8 f344_hole8
        0 9 true (-1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨false, true, 1⟩ f344_run8 f344_hole8
        0 10 true (-1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 2⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨false, true, 2⟩ f344_run8 f344_hole8
        3 6 true (-1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨false, true, 3⟩ f344_run8 f344_hole8
        7 4 true (1) (by decide) (by decide))
  else if h : actual = ⟨true, false, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨true, false, 3⟩ f344_run8 f344_hole8
        4 5 true (-1) (by decide) (by decide))
  else if h : actual = ⟨true, false, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨true, false, 4⟩ f344_run8 f344_hole8
        7 3 true (1) (by decide) (by decide))
  else if h : actual = ⟨true, true, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path5 8 ⟨true, true, 1⟩ f344_run8 f344_hole8
        1 8 true (-1) (by decide) (by decide))
  else f344_f0_closedFor actual

def close_e1 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p6 14 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨false, false, 0⟩ f344_run14 f344_hole14
        6 17 true (0) (by decide) (by decide))
  else if h : actual = ⟨false, true, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨false, true, 4⟩ f344_run14 f344_hole14
        8 10 true (2) (by decide) (by decide))
  else if h : actual = ⟨false, true, 5⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨false, true, 5⟩ f344_run14 f344_hole14
        6 9 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨true, false, 1⟩ f344_run14 f344_hole14
        32 19 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 2⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨true, false, 2⟩ f344_run14 f344_hole14
        24 15 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨true, false, 3⟩ f344_run14 f344_hole14
        6 13 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨true, false, 4⟩ f344_run14 f344_hole14
        6 11 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, true, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨true, true, 4⟩ f344_run14 f344_hole14
        8 10 true (2) (by decide) (by decide))
  else if h : actual = ⟨true, true, 5⟩ then
    some (by
      subst actual
      exact closeSide f344_path6 14 ⟨true, true, 5⟩ f344_run14 f344_hole14
        6 9 true (0) (by decide) (by decide))
  else none

def close_c1 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p7 33 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path7 33 ⟨false, false, 0⟩ f344_run33 f344_hole33
        9 25 false (4) (by decide) (by decide))
  else if h : actual = ⟨false, false, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path7 33 ⟨false, false, 3⟩ f344_run33 f344_hole33
        13 21 false (3) (by decide) (by decide))
  else if h : actual = ⟨false, true, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path7 33 ⟨false, true, 3⟩ f344_run33 f344_hole33
        48 20 true (2) (by decide) (by decide))
  else if h : actual = ⟨true, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path7 33 ⟨true, false, 1⟩ f344_run33 f344_hole33
        40 27 true (0) (by decide) (by decide))
  else if h : actual = ⟨true, false, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path7 33 ⟨true, false, 3⟩ f344_run33 f344_hole33
        13 21 false (3) (by decide) (by decide))
  else if h : actual = ⟨false, true, 4⟩ then
    some (by
      subst actual
      exact closeSweep .re)
  else if h : actual = ⟨false, true, 5⟩ then
    some (by
      subst actual
      exact closeSweep .rf)
  else if h : actual = ⟨true, false, 4⟩ then
    some (by
      subst actual
      exact closeSweep .le)
  else none

def close_b1 (actual : Move) :
    Option (WeightedTNFCertificate 7014 (stepAt f344_p8 87 actual) 6) :=
  if h : actual = ⟨false, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, false, 0⟩ f344_run87 f344_hole87
        23 65 true (-4) (by decide) (by decide))
  else if h : actual = ⟨false, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, false, 1⟩ f344_run87 f344_hole87
        211 81 false (5) (by decide) (by decide))
  else if h : actual = ⟨false, false, 5⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, false, 5⟩ f344_run87 f344_hole87
        95 129 true (1) (by decide) (by decide))
  else if h : actual = ⟨false, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, true, 0⟩ f344_run87 f344_hole87
        37 53 true (0) (by decide) (by decide))
  else if h : actual = ⟨false, true, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, true, 1⟩ f344_run87 f344_hole87
        59 38 true (3) (by decide) (by decide))
  else if h : actual = ⟨false, true, 2⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, true, 2⟩ f344_run87 f344_hole87
        59 34 true (3) (by decide) (by decide))
  else if h : actual = ⟨false, true, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, true, 3⟩ f344_run87 f344_hole87
        59 32 true (3) (by decide) (by decide))
  else if h : actual = ⟨false, true, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, true, 4⟩ f344_run87 f344_hole87
        58 30 true (2) (by decide) (by decide))
  else if h : actual = ⟨false, true, 5⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, true, 5⟩ f344_run87 f344_hole87
        31 57 true (-1) (by decide) (by decide))
  else if h : actual = ⟨true, false, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, false, 0⟩ f344_run87 f344_hole87
        59 42 true (3) (by decide) (by decide))
  else if h : actual = ⟨true, false, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, false, 1⟩ f344_run87 f344_hole87
        201 93 true (-3) (by decide) (by decide))
  else if h : actual = ⟨true, false, 2⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, false, 2⟩ f344_run87 f344_hole87
        189 89 true (-3) (by decide) (by decide))
  else if h : actual = ⟨true, false, 3⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, false, 3⟩ f344_run87 f344_hole87
        27 61 true (-4) (by decide) (by decide))
  else if h : actual = ⟨true, false, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, false, 4⟩ f344_run87 f344_hole87
        30 59 true (-2) (by decide) (by decide))
  else if h : actual = ⟨true, false, 5⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, false, 5⟩ f344_run87 f344_hole87
        31 73 true (-1) (by decide) (by decide))
  else if h : actual = ⟨true, true, 0⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, true, 0⟩ f344_run87 f344_hole87
        74 26 true (5) (by decide) (by decide))
  else if h : actual = ⟨true, true, 1⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, true, 1⟩ f344_run87 f344_hole87
        59 36 true (3) (by decide) (by decide))
  else if h : actual = ⟨true, true, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, true, 4⟩ f344_run87 f344_hole87
        58 30 true (2) (by decide) (by decide))
  else if h : actual = ⟨true, true, 5⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨true, true, 5⟩ f344_run87 f344_hole87
        31 57 true (-1) (by decide) (by decide))
  else if h : actual = ⟨false, false, 4⟩ then
    some (by
      subst actual
      exact closeSide f344_path8 87 ⟨false, false, 4⟩ f344_run87 f344_hole87
        79 382 false (9) (by decide) (by decide))
  else none

/-- The full F344 off-path screening closes 61 further cylinders.
    Every remaining residual is retained as an exact rooted child. -/
def completeF344Frontier (h : F344Never) : RootedFrontier 7014 f344_p1 :=
  expandOnlyWithClosures f344_path1 3 f344_c0 f344_run3 f344_hole3
    f344_halt_weight3 close_c0
    (expandOnlyWithClosures f344_path2 4 f344_d0 f344_run4 f344_hole4
      f344_halt_weight4 close_d0
      (expandOnlyWithClosures f344_path3 5 f344_e0 f344_run5 f344_hole5
        f344_halt_weight5 close_e0
        (expandOnlyWithClosures f344_path4 6 f344_f1 f344_run6 f344_hole6
          f344_halt_weight6 close_f1
          (expandOnlyWithClosures f344_path5 8 f344_f0 f344_run8 f344_hole8
            f344_halt_weight8 close_f0
            (expandOnlyWithClosures f344_path6 14 f344_e1 f344_run14 f344_hole14
              f344_halt_weight14 close_e1
              (expandOnlyWithClosures f344_path7 33 f344_c1 f344_run33 f344_hole33
                f344_halt_weight33 close_c1
                (expandOnlyWithClosures f344_path8 87 f344_b1 f344_run87 f344_hole87
                  f344_halt_weight87 close_b1
                  (RootedFrontier.closed f344_final_path (f344Certificate h)))))))))

def raw0CompleteFrontier (h : F344Never) : RootedFrontier 7014 raw0 :=
  RootedFrontier.expand raw0_path raw0_knownRun_two raw0_second_hole raw0_halt_weight
    (fun mv =>
      if hF344 : mv = f344_a1 then by
        subst mv
        exact completeF344Frontier h
      else if hClosed : mv ∈ raw0ClosedMoves then
        RootedFrontier.closed (raw0Child_path mv) (raw0ClosedCertificate mv hClosed)
      else RootedFrontier.residual (raw0Child_path mv))

def raw0CompleteResiduals (h : F344Never) : List (List Move × PartialMachine) :=
  residuals (raw0CompleteFrontier h)

theorem raw0CompleteResiduals_count (h : F344Never) :
    (raw0CompleteResiduals h).length = 118 := by
  simp [raw0CompleteResiduals, raw0CompleteFrontier, completeF344Frontier,
    expandOnlyWithClosures, close_c0, close_d0, close_e0, close_f1, close_f0,
    close_e1, close_c1, close_b1, f344_c0_closedFor, f344_d0_closedFor,
    f344_e0_closedFor, f344_f0_closedFor, f344_c0_loop_move,
    residuals, allMoves, raw0ClosedMoves, f344_a1, f344_c0, f344_d0, f344_e0,
    f344_f1, f344_f0, f344_e1, f344_c1, f344_b1]

theorem raw0CompleteFrontier_sound (h : F344Never) :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨ ∃ e ∈ raw0CompleteResiduals h, compatible e.2 m := by
  intro m hm
  rcases RootedFrontier.sound (raw0CompleteFrontier h) m hm with hb | ⟨address,q,ho,hq⟩
  · exact Or.inl hb
  · exact Or.inr ⟨(address,q), by simpa [raw0CompleteResiduals] using raw0OpenLeaf_mem_residuals ho, hq⟩

#print axioms closeSweep
#print axioms raw0CompleteResiduals_count
#print axioms raw0CompleteFrontier_sound
end BB6.Agent50F344OffpathComplete
