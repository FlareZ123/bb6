import I5D3Twelve
import I5D3E7Escape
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
open BB6.Agent35I5E7Escape

/-- The next exact regular stretch from the corrected twelfth A re-entry. -/
def raw13 : Option DRegular.L :=
  BB6.DRegularFast.fastRun 1897 BB6.Agent35I5Twelve.s12

def t13 : Nat :=
  ((raw13.getD (⟨0,0,0⟩ : DRegular.L)).a - 7) / 9

def e13 : DRegular.L := ⟨9*t13+7,7,1⟩

/-- Exact source-model checkpoint and the residue needed by the EEE source
    contract. The modulus 81 pins down the later A-packet boundary. -/
theorem raw13_data : raw13 = some e13 ∧ t13 % 81 = 76 := by decide

def u13 : Nat := (t13-1)/3

theorem t13_eq_three_u13_add_one : t13 = 3*u13+1 := by
  have hmod : t13 % 3 = 1 := by omega
  dsimp [u13]
  omega

theorem u13_mod27 : u13 % 27 = 25 := by
  have hraw : t13 % 81 = 76 := raw13_data.2
  rw [t13_eq_three_u13_add_one] at hraw
  omega

/-- Three exact E returns from the q=7 exceptional section produce this
    A-compatible packet. Its packet parameter is two larger than the
    explicit leading-one count in the source-end configuration. -/
def c13 : Packet := ⟨8*(64*u13+31)+11,4,8⟩

def k13 : Nat := (c13.a-3)/3

def s13 : DRegular.L := ⟨8*k13+35,3,2⟩

theorem c13_A_boundary : c13.a = 3*k13+3 := by
  have hu : u13 % 3 = 1 := by
    have h := u13_mod27
    omega
  have hmod : c13.a % 3 = 0 := by
    simp [c13]
    omega
  have hge : 3 ≤ c13.a := by
    simp [c13]
    omega
  dsimp [k13]
  omega

private theorem e13_source_start :
    BB6.Agent35I5E7Escape.sourceStart u13 7 =
      DRegularSource.sourceSection e13 := by
  simp [BB6.Agent35I5E7Escape.sourceStart,e13,
    t13_eq_three_u13_add_one]

private theorem e13_source_end_packet :
    BB6.Agent35I5E7Escape.sourceEnd u13 7 =
      BB6.Agent31PacketSource.packet c13.a 4 8
        BB6.Agent35I5Continuation.ys := by
  simp [BB6.Agent35I5E7Escape.sourceEnd,
    BB6.Agent31PacketSource.packet,BB6.Agent31PacketSource.word,
    c13,BB6.Agent35I5Continuation.ys,
    BB6.Agent35APacketGeneral.ys]

/-- The q=7 EEE escape is not a terminal off-language state on this
    residue class: its packet is an A(q=4,p=8) boundary and the exact
    original-source A macro re-enters the regular language. -/
theorem exceptional13_source :
    ObsEq
      (run (BB6.Agent35I5E7Escape.totalTime u13 7)
        (DRegularSource.sourceSection e13))
      (DRegularSource.sourceSection s13) := by
  have hE := BB6.Agent35I5E7Escape.exceptional_EEE_escape u13 7 (by omega)
  rw [e13_source_start] at hE
  rw [e13_source_end_packet] at hE
  rw [c13_A_boundary] at hE
  have hA :
      ObsEq
        (run (BB6.Agent35APacketGeneral.duration k13 4 2)
          (BB6.Agent31PacketSource.packet (3*k13+3) 4 8
            BB6.Agent35I5Continuation.ys))
        (DRegularSource.sourceSection s13) := by
    have hout : 8*k13+11+2*4+8*2 = 8*k13+35 := by omega
    simpa only [s13,hout] using
      (BB6.Agent35I5Continuation.a_packet_regular_obs k13 4 2)
  exact source_chain
    (BB6.Agent35I5E7Escape.totalTime u13 7)
    (BB6.Agent35APacketGeneral.duration k13 4 2)
    (DRegularSource.sourceSection e13)
    (BB6.Agent31PacketSource.packet (3*k13+3) 4 8
      BB6.Agent35I5Continuation.ys)
    (DRegularSource.sourceSection s13)
    hE hA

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

noncomputable def sourceElapsedTwelve : Nat :=
  Classical.choose BB6.Agent35I5Twelve.root_twelve_source

theorem sourceElapsedTwelve_spec :
    BB6.Agent35I5Eleven.sourceElapsedEleven ≤ sourceElapsedTwelve ∧
      ObsEq
        (run sourceElapsedTwelve (sourceUnary 5))
        (DRegularSource.sourceSection BB6.Agent35I5Twelve.s12) :=
  Classical.choose_spec BB6.Agent35I5Twelve.root_twelve_source

def sourceElapsedThirteen : Nat :=
  sourceElapsedTwelve + regCost13 +
    BB6.Agent35I5E7Escape.totalTime u13 7 +
    BB6.Agent35APacketGeneral.duration k13 4 2

/-- Full authentic blank-root source chain through the q=7 EEE/A re-entry. -/
theorem root_thirteen_source :
    ObsEq
      (run sourceElapsedThirteen (sourceUnary 5))
      (DRegularSource.sourceSection s13) := by
  have h12 := sourceElapsedTwelve_spec.2
  have hR := source_chain sourceElapsedTwelve regCost13
    (sourceUnary 5)
    (DRegularSource.sourceSection BB6.Agent35I5Twelve.s12)
    (DRegularSource.sourceSection e13)
    h12 reg13_obs
  have hFull := source_chain
    (sourceElapsedTwelve+regCost13)
    (BB6.Agent35I5E7Escape.totalTime u13 7 +
      BB6.Agent35APacketGeneral.duration k13 4 2)
    (sourceUnary 5)
    (DRegularSource.sourceSection e13)
    (DRegularSource.sourceSection s13)
    hR exceptional13_source
  simpa [sourceElapsedThirteen,Nat.add_assoc] using hFull

/-- The authentic parsed blank D3 execution remains unfrozen through the
    new q=7 EEE/A re-entry. -/
theorem parsed_D3_no_halt_through_thirteen :
    ∀ n : Nat, n ≤ 15+sourceElapsedThirteen →
      ¬ BB6.Portfolio.haltsAt
        (BB6.Portfolio.parseRLE BB6.Portfolio.rleD3)
        (0 : BB6.Portfolio.State) n := by
  have hRoot := root_thirteen_source
  have hObs := source_congr 1 hRoot
  have hstate := obs_state hObs
  have hrun :
      run (sourceElapsedThirteen+1) (sourceUnary 5) =
        run 1 (run sourceElapsedThirteen (sourceUnary 5)) := by
    exact CryptidBoundary.run_add _ _ _
  have hRight :
      (run 1 (DRegularSource.sourceSection s13)).st ≠ 6 := by
    simp [CryptidBoundary.run,CryptidBoundary.step,
      DRegularSource.sourceSection,CryptidBoundary.init,goL,s13]
  have hLive :
      (run (sourceElapsedThirteen+1) (sourceUnary 5)).st ≠ 6 := by
    rw [hrun]
    intro hbad
    exact hRight (hstate.symm.trans hbad)
  have hAll (k : Nat) (hk : k ≤ sourceElapsedThirteen+1) :
      (run k (sourceUnary 5)).st ≠ 6 :=
    no_frozen_before_live_endpoint
      (sourceUnary 5) (sourceElapsedThirteen+1) k hk hLive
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
    have hk : k ≤ sourceElapsedThirteen := by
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
#print axioms c13_A_boundary
#print axioms exceptional13_source
#print axioms root_thirteen_source
#print axioms parsed_D3_no_halt_through_thirteen

end BB6.Agent35I5Thirteen
