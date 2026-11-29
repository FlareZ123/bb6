import I5D3Twelve
import DAllQK208
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 180000
set_option maxHeartbeats 0

namespace BB6.Agent35I5Thirteen

open CryptidBoundary
open DRegular
open BB6.BoundaryPadding
open BB6.Agent19.Physical
open BB6.Portfolio
open BB6.Agent31PacketSource
open BB6.Agent31PacketRank
open BB6.Agent35I5Continuation
open BB6.Agent35I5Eleven
open BB6.Agent35I5Twelve

/-- The next exact regular stretch from the corrected twelfth A re-entry. -/
def raw13 : Option DRegular.L :=
  BB6.DRegularFast.fastRun 1897 BB6.Agent35I5Twelve.s12

def t13 : Nat :=
  ((raw13.getD (⟨0,0,0⟩ : DRegular.L)).a - 7) / 9

def e13 : DRegular.L := ⟨9*t13+7,7,1⟩

/-- Exact source-model checkpoint. The independently replayed residue is
    208 modulo 243, not the obsolete 76 modulo 81. -/
theorem raw13_data : raw13 = some e13 ∧ t13 % 243 = 208 := by decide

def v13 : Nat := t13/243

theorem t13_eq : t13 = BB6.Agent35DAllQK208Arith.t v13 := by
  have hm := raw13_data.2
  have hd := Nat.mod_add_div t13 243
  simp only [BB6.Agent35DAllQK208Arith.t,v13]
  omega

def s13 : DRegular.L := BB6.Agent35DAllQK208.outTwo v13 0
def exceptionalCost13 := BB6.Agent35DAllQK208.costTwo v13 0

/-- The seven exact source returns E/E/E/B/B/E/A restore L(.,3,2).
    This instantiates the entire parameterized residue family. -/
theorem exceptional13_source :
    ObsEq (run exceptionalCost13 (DRegularSource.sourceSection e13))
      (DRegularSource.sourceSection s13) := by
  have h := BB6.Agent35DAllQK208.q_mod2_source v13 0
  rw [←t13_eq] at h
  exact h

def regCost13 : Nat := DRegular.accumulated 1897 BB6.Agent35I5Twelve.s12

private theorem reg13_obs :
    ObsEq
      (run regCost13
        (DRegularSource.sourceSection BB6.Agent35I5Twelve.s12))
      (DRegularSource.sourceSection e13) := by
  have hc : DRegular.Canon BB6.Agent35I5Twelve.s12 := by
    constructor
    · simp [BB6.Agent35I5Twelve.s12] <;> omega
    · simp [BB6.Agent35I5Twelve.s12]
  exact BB6.Agent35I5Continuation.regular_source
    1897 BB6.Agent35I5Twelve.s12 e13 hc raw13_data.1

/-- Full authentic blank-root source chain through the q=7 E/E/E/B/B/E/A re-entry. -/
theorem root_thirteen_source :
    ∃ elapsed, BB6.Agent35I5Eleven.sourceElapsedEleven ≤ elapsed ∧
      ObsEq
        (run elapsed (sourceUnary 5))
        (DRegularSource.sourceSection s13) := by
  obtain ⟨elapsed,hbound,hRoot⟩ :=
    BB6.Agent35I5Twelve.root_twelve_source
  have hR := source_chain elapsed regCost13
    (sourceUnary 5)
    (DRegularSource.sourceSection BB6.Agent35I5Twelve.s12)
    (DRegularSource.sourceSection e13)
    hRoot reg13_obs
  have hFull := source_chain
    (elapsed+regCost13)
    exceptionalCost13
    (sourceUnary 5)
    (DRegularSource.sourceSection e13)
    (DRegularSource.sourceSection s13)
    hR exceptional13_source
  exact ⟨elapsed+regCost13+exceptionalCost13,
    by omega, hFull⟩

/-- The authentic parsed blank D3 execution remains unfrozen through the
    new q=7 E/E/E/B/B/E/A re-entry. -/
theorem parsed_D3_no_halt_through_thirteen :
    ∃ elapsed, BB6.Agent35I5Eleven.sourceElapsedEleven ≤ elapsed ∧
      ∀ n : Nat, n ≤ 15+elapsed →
        ¬ BB6.Portfolio.haltsAt
          (BB6.Portfolio.parseRLE BB6.Portfolio.rleD3)
          (0 : BB6.Portfolio.State) n := by
  obtain ⟨elapsed,hbound,hRoot⟩ := root_thirteen_source
  have hObs := source_congr 1 hRoot
  have hstate := obs_state hObs
  have hrun :
      run (elapsed+1) (sourceUnary 5) =
        run 1 (run elapsed (sourceUnary 5)) := by
    exact CryptidBoundary.run_add _ _ _
  have hRight :
      (run 1 (DRegularSource.sourceSection s13)).st ≠ 6 := by
    simp [CryptidBoundary.run,CryptidBoundary.step,
      DRegularSource.sourceSection,CryptidBoundary.init,goL,s13,BB6.Agent35DAllQK208.outTwo]
  have hLive :
      (run (elapsed+1) (sourceUnary 5)).st ≠ 6 := by
    rw [hrun]
    intro hbad
    exact hRight (hstate.symm.trans hbad)
  have hAll (k : Nat) (hk : k ≤ elapsed+1) :
      (run k (sourceUnary 5)).st ≠ 6 :=
    no_frozen_before_live_endpoint
      (sourceUnary 5) (elapsed+1) k hk hLive
  refine ⟨elapsed,hbound,?_⟩
  intro n hn hh
  by_cases hlt : n < 15
  · have hh' : BB6.Portfolio.haltsAt BB6.Portfolio.D3
        (0 : BB6.Portfolio.State) n := by
      simpa only [BB6.Portfolio.parsed_D3_eq] using hh
    have hd0 := BB6.Portfolio.D3_exact_halt_time n
    have hp := BB6.Portfolio.no_halt_before_prefix
      BB6.Portfolio.D0 (BB6.Portfolio.blank (1 : BB6.Portfolio.State))
      (BB6.Portfolio.F0Pure 5 (-3)) 15 n
      BB6.Portfolio.blank_root_B_to_I5 (hd0.mp hh')
    omega
  · have hge : 15 ≤ n := by omega
    let k := n-15
    have hk : k ≤ elapsed := by
      dsimp [k] at *
      omega
    have htime : 15+k=n := by omega
    have hh' : BB6.Portfolio.haltsAt
        (BB6.Portfolio.parseRLE BB6.Portfolio.rleD3)
        (0 : BB6.Portfolio.State) (15+k) := by
      simpa [htime] using hh
    have hfrozen :=
      (BB6.Agent19.Physical.parsed_D3_exact_source_time k).mp hh'
    exact (hAll (k+1) (by omega)) hfrozen.2

#print axioms raw13_data
#print axioms t13_eq
#print axioms exceptional13_source
#print axioms root_thirteen_source
#print axioms parsed_D3_no_halt_through_thirteen

end BB6.Agent35I5Thirteen
