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

/-- Specialize the absorption semantics while the stack is symbolic, avoiding
    definitional reduction of the enormous concrete encoded ray. -/
theorem phase1_absorb_reach (xs s : List Nat) :
    (cfg_F (0::TowerA0Out xs s) [5]) [target_tm]⊢^{(absorbAll xs []).1}
    (cfg_F (0::TowerA3 (absorbAll xs []).2 s) [5]) :=
  absorbAll_sound xs [] s

theorem phase1_reach :
    primBlank [target_tm]⊢^{phase1Weight}
      (cfg_F (0::TowerA3 initialDigits (bodyStack 56233 3)) [5]) := by
  have h1 : primBlank [target_tm]⊢^{6} (cfg_F [] [1]) := rule_AR_nil []
  have h2 : (cfg_F [] [1]) [target_tm]⊢^{7063998873248588}
      (cfg_F (0::TowerA0Out ksInitOut (bodyStack 56233 3)) [5]) :=
    Eq.mp (congrArg (fun l => (cfg_F [] [1]) [target_tm]⊢^{7063998873248588} (cfg_F l [5]))
      evalRLE_expectedPhase1L) phase1_raw_reach
  have h3 : (cfg_F (0::TowerA0Out ksInitOut (bodyStack 56233 3)) [5])
      [target_tm]⊢^{2802240621914934} (cfg_F (0::TowerA3 initialDigits (bodyStack 56233 3)) [5]) :=
    countedCast (phase1_absorb_reach ksInitOut (bodyStack 56233 3)) phase1_absorb_cost
  refine countedCast (ReachesIn.trans (ReachesIn.trans h1 h2) h3) ?_
  decide +kernel

#print axioms phase1_reach
end BB6.Agent3F067
