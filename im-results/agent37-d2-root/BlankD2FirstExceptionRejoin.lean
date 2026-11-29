import FourRootAnchorSource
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
open DRegularSource
open BB6.Padding

def seed15 : DRegular.L := ⟨15, 0, 0⟩

private theorem seed15_canon : DRegular.Canon seed15 := by
  decide

/-- The actual DRegular fast runner computes the first exceptional section
    from the I15 seed. This is not a second, independently coded transition
    system: fastRun_correct identifies it with DRegular.run. -/
def terminal15 : DRegular.L :=
  (BB6.DRegularFast.fastRun 9458 seed15).getD seed15

theorem terminal15_shape :
    terminal15.a % 243 = 121 ∧ terminal15.q = 9 ∧ terminal15.b = 1 := by
  unfold terminal15
  decide

private theorem terminal15_fastRun_some :
    BB6.DRegularFast.fastRun 9458 seed15 = some terminal15 := by
  cases h : BB6.DRegularFast.fastRun 9458 seed15 with
  | none =>
      have hbad : False := by
        simpa [terminal15, h, seed15] using terminal15_shape
      exact hbad.elim
  | some s =>
      simp [terminal15, h]

theorem terminal15_run :
    DRegular.run 9458 seed15 = some terminal15 := by
  rw [BB6.DRegularFast.fastRun_correct 9458 seed15 seed15_canon]
  exact terminal15_fastRun_some

def t15 : Nat := (terminal15.a - 4) / 9

private theorem terminal15_a : terminal15.a = 9 * t15 + 4 := by
  have hm9 : terminal15.a % 9 = 4 := by
    have hm := terminal15_shape.1
    omega
  dsimp [t15]
  omega

/-- The first exceptional unary parameter is in the residue class 13 mod 27. -/
theorem t15_mod27 : t15 % 27 = 13 := by
  have hm := terminal15_shape.1
  rw [terminal15_a] at hm
  omega

private def fixedTail : List Bool := false :: List.replicate 6 true

private theorem terminal15_E_input :
    DRegularSource.sourceSection terminal15 =
      CryptidBoundary.init
        (List.replicate (3 * (3 * t15) + 2) true ++
          false :: (CryptidBoundary.pairs 8 ++ [true, true])) := by
  simp only [DRegularSource.sourceSection]
  rw [terminal15_shape.2.1, terminal15_shape.2.2, terminal15_a]
  have hn : 9 * t15 + 4 - 2 = 3 * (3 * t15) + 2 := by omega
  rw [hn]
  simp [CryptidBoundary.init, CryptidBoundary.oppairs,
    CryptidBoundary.pairs, List.append_assoc]

private theorem e_output_packet :
    BB6.Agent32EAll.output (3 * t15) 8 [] =
      BB6.Agent31PacketSource.packet (24 * t15 + 5) 0 18 fixedTail := by
  simp [BB6.Agent32EAll.output, BB6.Agent31PacketSource.packet,
    BB6.Agent31PacketSource.word, fixedTail,
    CryptidBoundary.oppairs, List.append_assoc]
  omega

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
  convert (BB6.Agent2BoundaryBZero.b_zero_source (8 * t15 + 1) 18) using 1
  · simp [pow_two]
  · simp [fixedTail, ha]
    omega

def rejoin15 : DRegular.L := ⟨64 * t15 + 35, 1, 5⟩

private theorem regular_rejoin15_eq :
    BB6.Agent2BoundaryBZero.regularSection (64 * t15 + 35) 1 5 =
      DRegularSource.sourceSection rejoin15 := by
  simp only [BB6.Agent2BoundaryBZero.regularSection,
    DRegularSource.sourceSection, rejoin15]
  have hsub : 64 * t15 + 35 - 2 = 64 * t15 + 33 := by omega
  rw [hsub]
  have hrep :
      List.replicate (64 * t15 + 35) true =
        [true, true] ++ List.replicate (64 * t15 + 33) true := by
    calc
      _ = List.replicate (2 + (64 * t15 + 33)) true := by congr 1; omega
      _ = List.replicate 2 true ++ List.replicate (64 * t15 + 33) true :=
        (List.replicate_append_replicate).symm
      _ = _ := rfl
  rw [hrep]
  simp [CryptidBoundary.init, List.append_assoc]

private theorem obs_refl (c : CryptidBoundary.Cfg) : ObsEq c c := by
  change CfgEq (represent c) (represent c)
  exact ⟨tapeEq_refl _, rfl, tapeEq_refl _, rfl⟩

private theorem first_B_return_obs :
    ObsEq
      (CryptidBoundary.run
        (12 * (8 * t15 + 1) ^ 2 + 49 * (8 * t15 + 1) + 40)
        (BB6.Agent31PacketSource.packet (24 * t15 + 5) 0 18 fixedTail))
      (DRegularSource.sourceSection rejoin15) := by
  rw [first_B_return, regular_rejoin15_eq]
  exact obs_refl _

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
    exact obs_refl _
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

#print axioms terminal15_shape
#print axioms terminal15_run
#print axioms first_E_return
#print axioms root_D2_first_reentry

end BB6.Agent37D2
