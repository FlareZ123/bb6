/- Exact startup from the original blank configuration. -/
import F067RayPhase1
open BB6BlockFAR
namespace BB6.Agent3F067
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def initialDigits : List Nat := (absorbAll ksInitOut []).2
def phase1Weight : Nat := 9866239495163528

theorem phase1_raw_check :
    runPhase1Steps 11728 .F [] [(1,1)] =
      .stepped 7063998873248588 .F expectedPhase1L [(5,1)] := by
  decide +kernel

theorem initialDigits_check :
    initialDigits = [5,31,135,551,2215,8871,35495,141991,567975,2271911,9087655,36350630] := by
  decide +kernel

theorem initialDigits_ne_nil : initialDigits ≠ [] := by
  rw [initialDigits_check]
  decide

theorem phase1_absorb_cost : (absorbAll ksInitOut []).1 = 2802240621914934 := by
  decide +kernel

theorem phase1_reach :
    primBlank [target_tm]⊢^{phase1Weight}
      (cfg_F (0::TowerA3 initialDigits (bodyStack 56233 3)) [5]) := by
  have h1 := rule_AR_nil []
  change primBlank [target_tm]⊢^{6} (cfg_F [] [1]) at h1
  have h2 := runPhase1Steps_sound phase1_raw_check
  change (cfg_F [] [1]) [target_tm]⊢^{7063998873248588}
    (cfg_F (evalRLE expectedPhase1L) [5]) at h2
  rw [evalRLE_expectedPhase1L] at h2
  have h3 := absorbAll_sound ksInitOut [] (bodyStack 56233 3)
  change (cfg_F (0::TowerA0Out ksInitOut (bodyStack 56233 3)) [5])
    [target_tm]⊢^{(absorbAll ksInitOut []).1}
    (cfg_F (0::TowerA3 initialDigits (bodyStack 56233 3)) [5]) at h3
  rw [phase1_absorb_cost] at h3
  exact ReachesIn.trans (ReachesIn.trans h1 h2) h3

#print axioms phase1_reach
end BB6.Agent3F067
