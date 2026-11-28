/- Adapted from pinned Google DeepMind cryptids, Apache-2.0, exact cost. -/
import F067RayPhase1
open BB6BlockFAR
namespace BB6.Agent3F067
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def headForA (m : Nat) (U : List Nat) : List Nat :=
  match m with
  | 0 => 3 :: 9 :: U
  | m' + 1 => 3 :: 3 :: (List.replicate (8 * m' + 7) 0 ++ (6 :: U))

theorem partA_m0 (U R_bot : List Nat) :
    (cfg_F (0 :: 3 :: 9 :: U) (9 :: R_bot)) [target_tm]⊢^{26}
    (cfg_F (0 :: U) (0 :: 1 :: 1 :: 5 :: 10 :: R_bot)) := by
  refine countedPrepend (rule_F_zero_add_two (9 :: U) (9 :: R_bot) 1) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_zero (9 :: U) (0 :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  have h3 := rule_F_step3_all U (4 :: 10 :: R_bot) 0 3
  simpa [stepF3Right, bumpHead,bump,iter] using h3

theorem partA_mpos (m' : Nat) (U R_bot : List Nat) :
    (cfg_F (0 :: 3 :: 3 :: (List.replicate (8 * m' + 7) 0 ++ (6 :: U))) (9 :: R_bot)) [target_tm]⊢^{144*(m'+1)+26}
    (cfg_F (0 :: U) (0 :: 1 :: 1 :: (16 * (m' + 1) + 5) :: 10 :: R_bot)) := by
  let V := List.replicate (8 * m' + 7) 0 ++ (6 :: U)
  refine countedPrepend (rule_F_zero_add_two (3 :: V) (9 :: R_bot) 1) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_zero (3 :: V) (0 :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_F_add_three V (4 :: 10 :: R_bot) 0) (by omega) ?_
  try dsimp [bumpHead,bump]
  have hV : 0 :: V = List.replicate (4 * (2 * m' + 1) + 3 + 1) 0 ++ (6 :: U) := by
    have hlen : 4 * (2 * m' + 1) + 3 + 1 = 1 + (8 * m' + 7) := by omega
    rw [hlen, List.replicate_add]
    rfl
  rw [hV]
  refine countedPrepend (rule_F_zero4_all (2 * m' + 1) 3 (6 :: U) 5 (10 :: R_bot)) (by omega) ?_
  let d₁ := 5 + 8 * (2 * m' + 1)
  refine countedPrepend (rule_F_zero_zero (0 :: 0 :: 6 :: U) (0 :: d₁ :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_F_two (0 :: 6 :: U) (0 :: 0 :: d₁ :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_add_two_zero (6 :: U) (1 :: 0 :: d₁ :: 10 :: R_bot) 0) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_zero_zero (6 :: U) (3 :: 0 :: d₁ :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_step2_all (9 :: U) (0 :: d₁ :: 10 :: R_bot) 0 2) (by omega) ?_
  try dsimp [List.replicate]
  refine countedPrepend (rule_AR_zero_zero (0 :: 9 :: U) (0 :: d₁ :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_cons (3 :: 9 :: U) (10 :: R_bot) d₁) (by omega) ?_
  refine countedPrepend (rule_AR_add_two_zero (9 :: U) ((d₁ + 1) :: 10 :: R_bot) 1) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_zero (9 :: U) ((d₁ + 1 + 1 + 1) :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  have hd : d₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 16 * (m' + 1) + 4 := by
    dsimp [d₁]; omega
  rw [hd]
  have h14 := rule_F_step3_all U ((16 * (m' + 1) + 4) :: 10 :: R_bot) 0 3
  have hd2 : 16 * (m' + 1) + 4 + 1 = 16 * (m' + 1) + 5 := by omega
  have hh : (cfg_F (9::U) ((16*(m'+1)+4)::10::R_bot)) [target_tm]⊢^{15} (cfg_F (0::U) (0::1::1::(16*(m'+1)+5)::10::R_bot)) := by
    simpa [stepF3Right,bumpHead,bump,iter,hd2] using h14
  exact_counted hh

theorem partA_all (m : Nat) (U R_bot : List Nat) :
    (cfg_F (0 :: headForA m U) (9 :: R_bot)) [target_tm]⊢^{144*m+26}
    (cfg_F (0 :: U) (0 :: 1 :: 1 :: (16 * m + 5) :: 10 :: R_bot)) := by
  cases m with
  | zero => exact partA_m0 U R_bot
  | succ m' => exact partA_mpos m' U R_bot

def midRightTailRLE : RLEStack :=
  [ (9, 1), (0, 1), (105, 1), (1, 1), (409, 1), (9, 1), (1, 3), (10, 1),
    (8, 1), (1, 3), (97, 1), (1, 1), (1769, 1), (1, 1), (118217, 1), (9, 1),
    (1, 4), (9, 1), (1, 1), (9, 1), (1, 26), (9, 1), (1, 1), (9, 1),
    (1, 114), (9, 1), (1, 1), (9, 1), (1, 465), (10, 1), (8, 1), (1, 3),
    (5641, 1), (1, 1) ]

theorem partB_rle :
    runStepsRLE 189 true true true .F (pushRun 0 1 midPrefixRLE) [(0, 1), (1, 2)] =
    .stepped 1140348 .AR [(0, 1)] ((0, 1) :: (3, 1) :: (0, 1) :: (18, 1) :: midRightTailRLE) := by decide +kernel

theorem partB_step (L_bot R_bot' : List Nat) :
    (cfg_F (0 :: (midPrefix ++ L_bot)) (0 :: 1 :: 1 :: R_bot')) [target_tm]⊢^{1140348}
    (cfg_AR (0 :: L_bot) (0 :: 3 :: 0 :: 18 :: (evalRLE midRightTailRLE ++ R_bot'))) := by
  have h := runStepsRLE_sound_step L_bot R_bot' partB_rle
  simpa [evalStackCfg, evalRLEWith, tailFor, evalRLE_pushRun, midPrefix, evalRLE,
    List.append_assoc] using h

theorem partC_step (k : Nat) (R_tail : List Nat) :
    (cfg_AR [0, 3 * (k + 1), 2] (0 :: 3 :: 0 :: 18 :: R_tail)) [target_tm]⊢^{28*k+137}
    (cfg_AR [3 * (k + 2), 2] (28 :: R_tail)) := by
  refine countedPrepend (rule_AR_zero_zero [3 * (k + 1), 2] (3 :: 0 :: 18 :: R_tail)) (by omega) ?_
  try dsimp [bumpHead,bump]
  have hk1 : 3 * (k + 1) + 1 + 1 + 1 = 3 * (k + 2) := by omega
  rw [hk1]
  refine countedPrepend (rule_AR_step2_all [3 * (k + 2), 2] (0 :: 18 :: R_tail) 0 2) (by omega) ?_
  try dsimp [List.replicate]
  refine countedPrepend (rule_AR_zero_zero [0, 3 * (k + 2), 2] (0 :: 18 :: R_tail)) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_cons [3, 3 * (k + 2), 2] R_tail 18) (by omega) ?_
  refine countedPrepend (rule_AR_add_two_zero [3 * (k + 2), 2] (19 :: R_tail) 1) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_zero [3 * (k + 2), 2] (21 :: R_tail)) (by omega) ?_
  try dsimp [bumpHead,bump]
  have hk2 : 3 * (k + 2) = 3 * (k + 2) + 0 := by omega
  rw [hk2]
  refine countedPrepend (rule_F_step3_all [2] (25 :: R_tail) 0 (k + 2)) (by omega) ?_
  rw [stepF3Right_succ (k + 1) (25 :: R_tail)]
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_F_zero_add_two []
    (0 :: (List.replicate (k + 1) 1 ++ (26 :: R_tail))) 0) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_zero_zero []
    (0 :: 1 :: (List.replicate (k + 1) 1 ++ (26 :: R_tail)))) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_one_cons [2]
    (List.replicate (k + 1) 1 ++ (26 :: R_tail)) 1) (by omega) ?_
  refine countedPrepend (rule_AR_add_two_zero []
    (2 :: (List.replicate (k + 1) 1 ++ (26 :: R_tail))) 0) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_zero_zero []
    (4 :: (List.replicate (k + 1) 1 ++ (26 :: R_tail)))) (by omega) ?_
  try dsimp [bumpHead,bump]
  refine countedPrepend (rule_AR_step2_all [2]
    (List.replicate (k + 1) 1 ++ (26 :: R_tail)) 1 2) (by omega) ?_
  try dsimp [List.replicate]
  have h_rep : 1 :: 1 :: (List.replicate k 1 ++ (26 :: R_tail)) =
      List.replicate ((k + 1) + 1) 1 ++ (26 :: R_tail) := rfl
  rw [h_rep]
  refine countedPrepend (rule_AR_ones_all (k + 1) 0 [2] (26 :: R_tail)) (by omega) ?_
  rw [Nat.zero_add]
  refine countedPrepend (rule_AR_one_cons [0, 3 * (k + 1), 2] R_tail 26) (by omega) ?_
  refine countedPrepend (rule_AR_zero_zero [3 * (k + 1), 2] (27 :: R_tail)) (by omega) ?_
  try dsimp [bumpHead,bump]
  rw [hk1]
  exact_counted (ReachesIn.zero target_tm _)

theorem partD_rle :
    runStepsRLE 83 true true true .AR [] (pushRun 28 1 midRightTailRLE) =
    .stepped 141245 .AR ((0, 1) :: (3, 1) :: midPrefixRLE) [(1, 1)] := by decide +kernel

theorem partD_step (L_bot R_bot' : List Nat) :
    (cfg_AR L_bot (28 :: (evalRLE midRightTailRLE ++ R_bot'))) [target_tm]⊢^{141245}
    (cfg_AR (0 :: 3 :: (midPrefix ++ L_bot)) (1 :: R_bot')) := by
  have h := runStepsRLE_sound_step L_bot R_bot' partD_rle
  simpa [evalStackCfg, evalRLEWith, tailFor, evalRLE_pushRun, midPrefix, evalRLE,
    List.append_assoc] using h

theorem partE_step (m : Nat) (W R_bot : List Nat) :
    (cfg_AR (0 :: 3 :: W) (1 :: (16 * m + 5) :: 10 :: R_bot)) [target_tm]⊢^{16*m+60}
    (cfg_AR (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 3 :: (List.replicate (8 * m + 1) 0 ++ (6 :: W)))
      (0 :: R_bot)) := by
  refine countedPrepend (rule_AR_one_cons (0 :: 3 :: W) (10 :: R_bot) (16 * m + 5)) (by omega) ?_
  refine countedPrepend (rule_AR_zero_zero (3 :: W) ((16 * m + 5 + 1) :: 10 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  have hm1 : 16 * m + 5 + 1 + 1 = 2 * (8 * m + 3) + 1 := by omega
  rw [hm1]
  refine countedPrepend (rule_AR_step2_all (6 :: W) (10 :: R_bot) 1 (8 * m + 3)) (by omega) ?_
  have hrep1 : List.replicate (8 * m + 3) 0 ++ (6 :: W) =
      0 :: 0 :: (List.replicate (8 * m + 1) 0 ++ (6 :: W)) := by
    have heq : 8 * m + 3 = 2 + (8 * m + 1) := by omega
    rw [heq, List.replicate_add]
    rfl
  rw [hrep1]
  let V := List.replicate (8 * m + 1) 0 ++ (6 :: W)
  refine countedPrepend (rule_AR_one_cons (0 :: 0 :: V) R_bot 10) (by omega) ?_
  refine countedPrepend (rule_AR_zero_zero (0 :: V) (11 :: R_bot)) (by omega) ?_
  try dsimp [bumpHead,bump]
  have h6 := rule_AR_step2_all (3 :: V) R_bot 0 6
  exact_counted h6

theorem call11_core_subStep (m k : Nat) :
    SubStep (160*m+28*k+223+1140348+141245) (headForA m (midPrefix ++ [3 * (k + 1), 2]))
            (bodyStack (8 * m + 1) (3 * (k + 2))) := by
  intro R_bot
  let U := midPrefix ++ [3 * (k + 1), 2]
  let R_bot' := (16 * m + 5) :: 10 :: R_bot
  have h := ReachesIn.trans (partA_all m U R_bot) (ReachesIn.trans (partB_step [3 * (k + 1), 2] R_bot') (ReachesIn.trans (partC_step k (evalRLE midRightTailRLE ++ R_bot')) (ReachesIn.trans (partD_step [3 * (k + 2), 2] R_bot') (partE_step m (midPrefix ++ [3 * (k + 2), 2]) R_bot))))
  exact_counted h

theorem call11_subStep (m k : Nat) :
    SubStep (160*m+28*k+397+1140348+141245) (B3 3 (headForA m (midPrefix ++ [3 * (k + 1), 2])))
            (A0 4 (bodyStack (8 * m + 1) (3 * (k + 2)))) := by
  have h := subStep_B3 3 (call11_core_subStep m k)
  have he : 160*m+28*k+223+1140348+141245+14*3+132 = 160*m+28*k+397+1140348+141245 := by omega
  rw [he] at h
  exact h
#print axioms call11_subStep
end BB6.Agent3F067
