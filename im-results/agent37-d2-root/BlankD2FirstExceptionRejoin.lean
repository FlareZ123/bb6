import FourRootAnchorSource
import DRegularFirstExit
import EAllDouble
import PacketSource
import BoundaryBZero
import DRegularFast
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 180000
set_option maxHeartbeats 0

namespace BB6.Agent37D2

open CryptidBoundary
open BB6.BoundaryPadding

/-- Forget the duplicated record type used by the independent first-exit
    arithmetic model. -/
def toRoot (s : DRegular.L) : BB6.DRootL.S := ⟨s.a, s.q, s.b⟩

def fromRoot (s : BB6.DRootL.S) : DRegular.L := ⟨s.a, s.q, s.b⟩

/-- The first-exit arithmetic table is exactly the DRegular transition table.
    This is the critical bridge from the finite arithmetic certificate to the
    source-transported DRegular semantics. -/
private theorem step_commutes (s : DRegular.L) (hc : DRegular.Canon s) :
    (DRegular.next s).map toRoot = BB6.DRootL.step (toRoot s) := by
  cases s with
  | mk a q b =>
      rcases hc with ⟨ha, hcanon⟩
      rcases hcanon with hqne | hb0
      · simp [toRoot, BB6.DRootL.step, DRegular.next, ha, hqne] <;> omega
      · simp [toRoot, BB6.DRootL.step, DRegular.next, ha, hb0] <;> omega

private theorem run_commutes (n : Nat) (s : DRegular.L)
    (hc : DRegular.Canon s) :
    (DRegular.run n s).map toRoot =
      BB6.DRootL.run n (some (toRoot s)) := by
  induction n generalizing s with
  | zero =>
      rfl
  | succ n ih =>
      cases h : DRegular.next s with
      | none =>
          have hstep := step_commutes s hc
          simp [DRegular.run, BB6.DRootL.run, h, hstep,
            BB6.DRootL.run_none]
      | some t =>
          have ht : DRegular.Canon t :=
            BB6.DRegularFast.run_canon 1 s t hc (by simp [DRegular.run, h])
          have hstep := step_commutes s hc
          simp [DRegular.run, BB6.DRootL.run, h, hstep, ih t ht]

/-- Extract the exact first exceptional section from the checked 9,458-step
    arithmetic run. none is only an exit from the regular-section grammar. -/
private theorem model_terminal15 :
    ∃ s : BB6.DRootL.S,
      BB6.DRootL.run 9458 BB6.DRootL.seed15 = some s ∧
      s.a % 243 = 121 ∧ s.q = 9 ∧ s.b = 1 := by
  cases h : BB6.DRootL.run 9458 BB6.DRootL.seed15 with
  | none =>
      have hx := BB6.DRootL.seed15_exception
      exact (by simpa [h] using hx : False).elim
  | some s =>
      have hx : s.a % 243 = 121 ∧ s.q = 9 ∧ s.b = 1 := by
        simpa [h] using BB6.DRootL.seed15_exception
      exact ⟨s, h, hx.1, hx.2.1, hx.2.2⟩

noncomputable def modelStop15 : BB6.DRootL.S :=
  Classical.choose model_terminal15

private theorem modelStop15_spec :
    BB6.DRootL.run 9458 BB6.DRootL.seed15 = some modelStop15 ∧
    modelStop15.a % 243 = 121 ∧ modelStop15.q = 9 ∧ modelStop15.b = 1 :=
  Classical.choose_spec model_terminal15

def seed15 : DRegular.L := ⟨15, 0, 0⟩

def terminal15 : DRegular.L := fromRoot modelStop15

private theorem seed15_canon : DRegular.Canon seed15 := by
  constructor
  · norm_num [seed15]
  · exact Or.inr rfl

/-- Transfer the finite first-exit certificate to the actual DRegular
    transition function, not merely the duplicate arithmetic model. -/
theorem terminal15_run :
    DRegular.run 9458 seed15 = some terminal15 := by
  have hcomm := run_commutes 9458 seed15 seed15_canon
  have hseed : toRoot seed15 = ⟨15, 0, 0⟩ := rfl
  have hmodel :
      BB6.DRootL.run 9458 (some (toRoot seed15)) = some modelStop15 := by
    simpa [hseed, BB6.DRootL.seed15] using modelStop15_spec.1
  rw [hmodel] at hcomm
  cases hr : DRegular.run 9458 seed15 with
  | none =>
      simp [hr] at hcomm
  | some s =>
      have hs : toRoot s = modelStop15 := by
        simpa [hr] using hcomm
      have hEq : s = terminal15 := by
        cases s
        cases modelStop15
        cases hs
        rfl
      simpa [hr, hEq]

theorem terminal15_shape :
    terminal15.a % 243 = 121 ∧ terminal15.q = 9 ∧ terminal15.b = 1 := by
  simpa [terminal15, fromRoot] using modelStop15_spec.2

def t15 : Nat := (terminal15.a - 4) / 9

private theorem terminal15_a : terminal15.a = 9 * t15 + 4 := by
  have hm := terminal15_shape.1
  have hm9 : terminal15.a % 9 = 4 := by omega
  simp [t15]
  omega

/-- The first exceptional unary parameter is in the residue class 13 mod 27. -/
theorem t15_mod27 : t15 % 27 = 13 := by
  have hm := terminal15_shape.1
  rw [terminal15_a] at hm
  simp [t15] at *
  omega

private def fixedTail : List Bool := false :: List.replicate 6 true

private theorem terminal15_E_input :
    DRegularSource.sourceSection terminal15 =
      CryptidBoundary.init
        (List.replicate (3 * (3 * t15) + 2) true ++
          false :: (CryptidBoundary.pairs 8 ++ [true, true])) := by
  rw [terminal15_a]
  have hn : 9 * t15 + 4 - 2 = 3 * (3 * t15) + 2 := by omega
  simp [DRegularSource.sourceSection, CryptidBoundary.init, hn,
    CryptidBoundary.oppairs, CryptidBoundary.pairs, List.append_assoc]

private theorem e_output_packet :
    BB6.Agent32EAll.output (3 * t15) 8 [] =
      BB6.Agent31PacketSource.packet (24 * t15 + 5) 0 18 fixedTail := by
  simp [BB6.Agent32EAll.output, BB6.Agent31PacketSource.packet,
    BB6.Agent31PacketSource.word, fixedTail,
    CryptidBoundary.oppairs, List.append_assoc]

/-- The q=9 first E exception is not a halt: its complete E return is the
    exact p=18 source packet. -/
theorem first_E_return :
    ObsEq
      (CryptidBoundary.run (BB6.Agent32EAll.duration (3 * t15) 8)
        (DRegularSource.sourceSection terminal15))
      (BB6.Agent31PacketSource.packet (24 * t15 + 5) 0 18 fixedTail) := by
  rw [terminal15_E_input, ← e_output_packet]
  exact BB6.Agent32EAll.all_e_double_implicit_blank (3 * t15) 8

private theorem first_B_return :
    CryptidBoundary.run
      (12 * (8 * t15 + 1) ^ 2 + 49 * (8 * t15 + 1) + 40)
      (BB6.Agent31PacketSource.packet (24 * t15 + 5) 0 18 fixedTail) =
      BB6.Agent2BoundaryBZero.regularSection (64 * t15 + 35) 1 5 := by
  have ha : 24 * t15 + 5 = 3 * (8 * t15 + 1) + 2 := by omega
  simpa [fixedTail, ha] using
    (BB6.Agent2BoundaryBZero.b_zero_source (8 * t15 + 1) 18)

def rejoin15 : DRegular.L := ⟨64 * t15 + 35, 1, 5⟩

private theorem regular_rejoin15_eq :
    BB6.Agent2BoundaryBZero.regularSection (64 * t15 + 35) 1 5 =
      DRegularSource.sourceSection rejoin15 := by
  simp [rejoin15, BB6.Agent2BoundaryBZero.regularSection,
    DRegularSource.sourceSection, CryptidBoundary.init,
    CryptidBoundary.oppairs, List.append_assoc]

private theorem first_B_return_obs :
    ObsEq
      (CryptidBoundary.run
        (12 * (8 * t15 + 1) ^ 2 + 49 * (8 * t15 + 1) + 40)
        (BB6.Agent31PacketSource.packet (24 * t15 + 5) 0 18 fixedTail))
      (DRegularSource.sourceSection rejoin15) := by
  rw [first_B_return, regular_rejoin15_eq]
  exact cfgEq_refl _

def root_D2_first_reentry_time : Nat :=
  92 + DRegular.accumulated 9458 seed15 +
    BB6.Agent32EAll.duration (3 * t15) 8 +
    (12 * (8 * t15 + 1) ^ 2 + 49 * (8 * t15 + 1) + 40)

/-- Original-source theorem: the authentic blank D2 root reaches the
    canonical DRegular section L(64*t15+35,1,5). The proof composes the
    92-step blank-root anchor, the 9,458-step regular excursion, the complete
    q=9 E packet, and the exact zero-pair B return. -/
theorem root_D2_first_reentry :
    ObsEq
      (CryptidBoundary.run root_D2_first_reentry_time
        (BB6.Agent36.sourceBlank (2 : Fin 6)))
      (DRegularSource.sourceSection rejoin15) := by
  have hrootEq :
      CryptidBoundary.run 92 (BB6.Agent36.sourceBlank (2 : Fin 6)) =
        DRegularSource.sourceSection seed15 := by
    simpa [seed15, BB6.Agent26.GrowthBands.seed] using
      BB6.Agent36.root_D2_to_seed15
  have hroot :
      ObsEq
        (CryptidBoundary.run 92 (BB6.Agent36.sourceBlank (2 : Fin 6)))
        (DRegularSource.sourceSection seed15) := by
    rw [hrootEq]
    exact cfgEq_refl _
  have hreg :=
    (BB6.DRegularSourceShift.paired_original_run
      seed15 terminal15 9458 0 seed15_canon terminal15_run).1
  have h01 :=
    BB6.BoundaryPadding.source_chain
      92 (DRegular.accumulated 9458 seed15) _ _ _ hroot hreg
  have h12 :=
    BB6.BoundaryPadding.source_chain
      (92 + DRegular.accumulated 9458 seed15)
      (BB6.Agent32EAll.duration (3 * t15) 8) _ _ _ h01 first_E_return
  exact BB6.BoundaryPadding.source_chain
    (92 + DRegular.accumulated 9458 seed15 +
      BB6.Agent32EAll.duration (3 * t15) 8)
    (12 * (8 * t15 + 1) ^ 2 + 49 * (8 * t15 + 1) + 40)
    _ _ _ h12 first_B_return_obs

#print axioms terminal15_run
#print axioms first_E_return
#print axioms root_D2_first_reentry

end BB6.Agent37D2
