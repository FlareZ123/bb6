/- Exact startup from the original blank configuration. -/
import F067RayStartupChunks
open BB6BlockFAR
namespace BB6.Agent3F067
set_option maxRecDepth 1000000
set_option maxHeartbeats 500000

def initialDigits : List Nat := (absorbAll ksInitOut []).2
def phase1Weight : Nat := 9866239495163528

theorem initialDigits_check :
    initialDigits = [5,31,135,551,2215,8871,35495,141991,567975,2271911,9087655,36350630] := by
  decide +kernel

theorem initialDigits_ne_nil : initialDigits ≠ [] := by
  rw [initialDigits_check]
  decide

theorem phase1_absorb_cost : (absorbAll ksInitOut []).1 = 2802240621914934 := by
  decide +kernel

theorem phase1_absorb_reach (xs s : List Nat) :
    (cfg_F (0::TowerA0Out xs s) [5]) [target_tm]⊢^{(absorbAll xs []).1}
    (cfg_F (0::TowerA3 (absorbAll xs []).2 s) [5]) :=
  absorbAll_sound xs [] s

/-- Compose with symbolic endpoint and counts before instantiation. -/
theorem phase1_join_symbolic (L xs S : List Nat) (n a total : Nat)
    (h : (cfg_F [] [1]) [target_tm]⊢^{n} (cfg_F L [5]))
    (hL : L = 0 :: TowerA0Out xs S)
    (ha : (absorbAll xs []).1 = a)
    (ht : 6+n+a = total) :
    primBlank [target_tm]⊢^{total}
      (cfg_F (0::TowerA3 (absorbAll xs []).2 S) [5]) := by
  have h2 : (cfg_F [] [1]) [target_tm]⊢^{n} (cfg_F (0::TowerA0Out xs S) [5]) := hL ▸ h
  have h3 := countedCast (phase1_absorb_reach xs S) ha
  exact countedCast (ReachesIn.trans (ReachesIn.trans (rule_AR_nil []) h2) h3) ht

theorem phase1_total_check : 6+7063998873248588+2802240621914934=phase1Weight := by decide +kernel

theorem phase1_reach :
    primBlank [target_tm]⊢^{phase1Weight}
      (cfg_F (0::TowerA3 initialDigits (bodyStack 56233 3)) [5]) :=
  phase1_join_symbolic (evalRLE expectedPhase1L) ksInitOut (bodyStack 56233 3)
    7063998873248588 2802240621914934 phase1Weight phase1_raw_reach
    evalRLE_expectedPhase1L phase1_absorb_cost phase1_total_check

#print axioms phase1_reach
end BB6.Agent3F067
