import FourRootAnchorSource
import D2Arithmetic
import D2Q4Rejoin

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace BB6.Agent37D2Three

open CryptidBoundary BB6.BoundaryPadding
open BB6.Agent37D2Arithmetic

private theorem close1 (t : Nat) :
    ObsEq
      (run (BB6.Agent32EAll.duration (3*t) 8 + BB6.Agent25BGeneral.bCost t)
        (DRegularSource.sourceSection ⟨9*t+4,9,1⟩))
      (DRegularSource.sourceSection ⟨64*t+35,1,5⟩) := by
  have h : 64*t+21+2*7 = 64*t+35 := by omega
  simpa only [h] using BB6.Agent25BGeneral.exceptional_EB_general t 7

private theorem close3 (t : Nat) :
    ObsEq
      (run (BB6.Agent32EAll.duration (3*t) 2 + BB6.Agent25BGeneral.bCost t)
        (DRegularSource.sourceSection ⟨9*t+4,3,1⟩))
      (DRegularSource.sourceSection ⟨64*t+23,1,5⟩) := by
  have h : 64*t+21+2*1 = 64*t+23 := by omega
  simpa only [h] using BB6.Agent25BGeneral.exceptional_EB_general t 1

def time1 : Nat :=
  92 + DRegular.accumulated 9458 seed15 +
    (BB6.Agent32EAll.duration (3*t1) 8 + BB6.Agent25BGeneral.bCost t1)

theorem root_D2_first_reentry :
    ObsEq (run time1 (BB6.Agent36.sourceBlank (2 : Fin 6)))
      (DRegularSource.sourceSection rejoin1) := by
  have h0 : run 92 (BB6.Agent36.sourceBlank (2 : Fin 6)) =
      DRegularSource.sourceSection seed15 := by
    simpa only [seed15, BB6.Agent26.GrowthBands.seed] using BB6.Agent36.root_D2_to_seed15
  have hreg := (BB6.DRegularSourceShift.paired_original_run
    seed15 terminal1 9458 0 seed15_canon run1).1
  have hstart : ObsEq
      (run (92+DRegular.accumulated 9458 seed15)
        (BB6.Agent36.sourceBlank (2 : Fin 6)))
      (DRegularSource.sourceSection terminal1) := by
    rw [run_add, h0]
    exact hreg
  have hclose : ObsEq
      (run (BB6.Agent32EAll.duration (3*t1) 8 + BB6.Agent25BGeneral.bCost t1)
        (DRegularSource.sourceSection terminal1))
      (DRegularSource.sourceSection rejoin1) := by
    have h := congrArg DRegularSource.sourceSection terminal1_eq
    rw [h]
    exact close1 t1
  exact source_chain _ _ _ _ _ hstart hclose

def time2 : Nat :=
  time1 + DRegular.accumulated 3229 rejoin1 + BB6.Agent37D2Q4.q4Time m2

theorem root_D2_second_reentry :
    ObsEq (run time2 (BB6.Agent36.sourceBlank (2 : Fin 6)))
      (DRegularSource.sourceSection rejoin2) := by
  have hreg := (BB6.DRegularSourceShift.paired_original_run
    rejoin1 terminal2 3229 0 rejoin1_canon run2).1
  have hclose : ObsEq
      (run (BB6.Agent37D2Q4.q4Time m2) (DRegularSource.sourceSection terminal2))
      (DRegularSource.sourceSection rejoin2) := by
    have h := congrArg DRegularSource.sourceSection terminal2_eq
    rw [h]
    exact BB6.Agent37D2Q4.q4_rejoin m2
  exact source_chain _ _ _ _ _
    (source_chain _ _ _ _ _ root_D2_first_reentry hreg) hclose

def time3 : Nat :=
  time2 + DRegular.accumulated 7946 rejoin2 +
    (BB6.Agent32EAll.duration (3*t3) 2 + BB6.Agent25BGeneral.bCost t3)

theorem root_D2_third_reentry :
    ObsEq (run time3 (BB6.Agent36.sourceBlank (2 : Fin 6)))
      (DRegularSource.sourceSection rejoin3) := by
  have hreg := (BB6.DRegularSourceShift.paired_original_run
    rejoin2 terminal3 7946 0 rejoin2_canon run3).1
  have hclose : ObsEq
      (run (BB6.Agent32EAll.duration (3*t3) 2 + BB6.Agent25BGeneral.bCost t3)
        (DRegularSource.sourceSection terminal3))
      (DRegularSource.sourceSection rejoin3) := by
    have h := congrArg DRegularSource.sourceSection terminal3_eq
    rw [h]
    exact close3 t3
  exact source_chain _ _ _ _ _
    (source_chain _ _ _ _ _ root_D2_second_reentry hreg) hclose

/-- The third reentry preserves the all-time halting question, not just
    bounded reachability. -/
theorem root_D2_halts_iff_rejoin3 :
    BB6.Agent36.SourceHalts (BB6.Agent36.sourceBlank (2 : Fin 6)) ↔
      BB6.Agent36.SourceHalts (DRegularSource.sourceSection rejoin3) := by
  exact (BB6.Agent36.halts_after_exact_prefix time3 _ _ rfl).trans
    (BB6.Agent36.source_halts_iff_obsEq root_D2_third_reentry)

#print axioms root_D2_first_reentry
#print axioms root_D2_second_reentry
#print axioms root_D2_third_reentry
#print axioms root_D2_halts_iff_rejoin3

end BB6.Agent37D2Three
