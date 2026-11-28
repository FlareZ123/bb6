/- Adapted from Google LLC 2026, Apache-2.0, and Agent48 CountedAtoms.lean. -/
import F067RayCompat
import TowerCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3F067
open BB6BlockFAR
theorem bumpHead_iterate_cons (k v : Nat) (L : List Nat) :
    bumpHead^[k] (v :: L) = (v + k) :: L := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change bumpHead^[k] ((v+1)::L) = _
    rw [ih (v+1)]
    have h : v + 1 + k = v + (k + 1) := by omega
    rw [h]

theorem bumpHead_iterate_nil (k : Nat) :
    bumpHead^[k + 1] [] = [k] := by
  rw [Function.iterate_succ_apply]
  change bumpHead^[k] [0] = [k]
  rw [bumpHead_iterate_cons,Nat.zero_add]

theorem bumpHead2_iterate_eq (k : Nat) (R : List Nat) :
    (fun R => bumpHead (bumpHead R))^[k] R = bumpHead^[2 * k] R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [Function.iterate_succ_apply', ih, h2, Function.iterate_add_apply]
    rfl

def stepF3Right : Nat → List Nat → List Nat
  | 0, R => R
  | k + 1, R => stepF3Right k (0 :: bumpHead R)

theorem stepF3Right_succ (k : Nat) (R : List Nat) :
    stepF3Right (k + 1) R = 0 :: (List.replicate k 1 ++ bumpHead R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [stepF3Right, ih (0 :: bumpHead R)]
    have h : List.replicate (k + 1) 1 ++ bumpHead R = List.replicate k 1 ++ (1 :: bumpHead R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h]
    rfl

theorem rule_F_step3_all (L R : List Nat) (a k : Nat) :
    (cfg_F ((3 * k + a) :: L) R) [target_tm]⊢^{5*k}
    (cfg_F (a :: L) (stepF3Right k R)) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, stepF3Right]
    try exact_counted ReachesIn.zero _ _
  | succ k ih =>
    have h1 : 3 * (k + 1) + a = (3 * k + a) + 3 := by omega
    rw [h1, stepF3Right]
    exact_counted ReachesIn.trans ((rule_F_add_three L R (3 * k + a))) (ih (0 :: bumpHead R))

theorem rule_AR_step2_all (L R : List Nat) (d k : Nat) :
    (cfg_AR L ((2 * k + d) :: R)) [target_tm]⊢^{2*k}
    (cfg_AR (List.replicate k 0 ++ L) (d :: R)) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate, List.nil_append]
    try exact_counted ReachesIn.zero _ _
  | succ k ih =>
    have h1 : 2 * (k + 1) + d = (2 * k + d) + 2 := by omega
    have h2 : List.replicate (k + 1) 0 ++ L = List.replicate k 0 ++ (0 :: L) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h1, h2]
    exact_counted ReachesIn.trans ((rule_AR_add_two L R (2 * k + d))) (ih (0 :: L))

theorem rule_AR_add_two_zero_all (L R : List Nat) (a k : Nat) :
    (cfg_AR ((2 * k + a) :: L) (0 :: R)) [target_tm]⊢^{4*k}
    (cfg_AR (a :: L) (0 :: (fun R => bumpHead (bumpHead R))^[k] R)) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_zero, id_eq]
    try exact_counted ReachesIn.zero _ _
  | succ k ih =>
    have h_eq : 2 * (k + 1) + a = 2 * k + a + 2 := by omega
    rw [h_eq, Function.iterate_succ_apply]
    exact_counted ReachesIn.trans ((rule_AR_add_two_zero L R (2 * k + a)))
      (ih (bumpHead (bumpHead R)))

theorem rule_F_zero4_one (L : List Nat) (d : Nat) (R : List Nat) :
    (cfg_F (0 :: 0 :: 0 :: 0 :: 0 :: L) (0 :: d :: R)) [target_tm]⊢^{72}
    (cfg_F (0 :: L) (0 :: (d + 8) :: R)) := by
  refine countedPrepend ((rule_F_zero_zero (0 :: 0 :: 0 :: L) (0 :: d :: R))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_F_two (0 :: 0 :: L) (0 :: 0 :: d :: R))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: L) (1 :: 0 :: d :: R) 0)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_zero_zero (0 :: L) (3 :: 0 :: d :: R))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two (3 :: L) (0 :: d :: R) 2)) (by omega) ?_
  refine countedPrepend ((rule_AR_add_two (0 :: 3 :: L) (0 :: d :: R) 0)) (by omega) ?_
  refine countedPrepend ((rule_AR_zero_zero (0 :: 3 :: L) (0 :: d :: R))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_one_cons (3 :: 3 :: L) R d)) (by omega) ?_
  refine countedPrepend ((rule_AR_add_two_zero (3 :: L) ((d + 1) :: R) 1)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_one_zero (3 :: L) ((d + 1 + 1 + 1) :: R))) (by omega) ?_
  try dsimp [bumpHead, bump]
  have hd : d + 1 + 1 + 1 + 1 + 1 + 1 + 1 = d + 7 := by omega
  rw [hd]
  refine countedPrepend ((rule_F_add_three L ((d + 7) :: R) 0)) (by omega) ?_
  try dsimp [bumpHead, bump]
  try exact_counted ReachesIn.zero _ _

theorem rule_F_zero4_all (k r : Nat) (L : List Nat) (d : Nat) (R : List Nat) :
    (cfg_F (List.replicate (4 * k + r + 1) 0 ++ L) (0 :: d :: R)) [target_tm]⊢^{72*k}
    (cfg_F (List.replicate (r + 1) 0 ++ L) (0 :: (d + 8 * k) :: R)) := by
  induction k generalizing d with
  | zero =>
    simp
    try exact_counted ReachesIn.zero _ _
  | succ k ih =>
    have h_rep : List.replicate (4 * (k + 1) + r + 1) 0 ++ L =
        0 :: 0 :: 0 :: 0 :: 0 :: (List.replicate (4 * k + r) 0 ++ L) := by
      have h_eq : 4 * (k + 1) + r + 1 = 5 + (4 * k + r) := by omega
      rw [h_eq, List.replicate_add]
      rfl
    rw [h_rep]
    refine countedPrepend (rule_F_zero4_one (List.replicate (4 * k + r) 0 ++ L) d R) (by omega) ?_
    have h_rep2 : 0 :: (List.replicate (4 * k + r) 0 ++ L) = List.replicate (4 * k + r + 1) 0 ++ L := by
      rw [← List.cons_append, ← List.replicate_succ]
    rw [h_rep2]
    have hd : d + 8 * (k + 1) = (d + 8) + 8 * k := by omega
    rw [hd]
    exact_counted ih (d + 8)

theorem rule_AR_zero_ones_all (m b : Nat) (L R : List Nat) :
    (cfg_AR (0 :: b :: L) (0 :: (List.replicate m 1 ++ R))) [target_tm]⊢^{9*m}
    (cfg_AR (0 :: (b + 3 * m) :: L) (0 :: R)) := by
  induction m generalizing b with
  | zero =>
    simp
    try exact_counted ReachesIn.zero _ _
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine countedPrepend ((rule_AR_zero_zero (b :: L) (1 :: (List.replicate m 1 ++ R)))) (by omega) ?_
    try dsimp [bumpHead, bump]
    refine countedPrepend ((rule_AR_add_two ((b + 3) :: L) (List.replicate m 1 ++ R) 0)) (by omega) ?_
    have hb : b + 3 * (m + 1) = (b + 3) + 3 * m := by omega
    rw [hb]
    exact_counted ih (b + 3)

theorem rule_AR_ones_all (m b : Nat) (L R : List Nat) :
    (cfg_AR (0 :: b :: L) (List.replicate (m + 1) 1 ++ R)) [target_tm]⊢^{23*m}
    (cfg_AR (0 :: (b + 3 * m) :: L) (1 :: R)) := by
  induction m generalizing b with
  | zero =>
    simp
    try exact_counted ReachesIn.zero _ _
  | succ m ih =>
    have h_rep : List.replicate (m + 2) 1 ++ R = 1 :: 1 :: (List.replicate m 1 ++ R) := rfl
    rw [h_rep]
    refine countedPrepend ((rule_AR_one_cons (0 :: b :: L) (List.replicate m 1 ++ R) 1)) (by omega) ?_
    refine countedPrepend ((rule_AR_zero_zero (b :: L) (2 :: (List.replicate m 1 ++ R)))) (by omega) ?_
    try dsimp [bumpHead, bump]
    refine countedPrepend ((rule_AR_add_two ((b + 3) :: L) (List.replicate m 1 ++ R) 1)) (by omega) ?_
    have h_rep2 : 1 :: (List.replicate m 1 ++ R) = List.replicate (m + 1) 1 ++ R := rfl
    rw [h_rep2]
    have hb : b + 3 * (m + 1) = (b + 3) + 3 * m := by omega
    rw [hb]
    exact_counted ih (b + 3)

-- ============================================================================
-- Section 3: 6-Rule Inductive Tower Algebra
-- ============================================================================

def A3 (k : Nat) (tail : List Nat) : List Nat :=
  6 :: 0 :: 0 :: 0 :: (3 * k + 3) :: 3 :: 0 :: tail

def A0 (k : Nat) (tail : List Nat) : List Nat :=
  6 :: 0 :: 0 :: 0 :: (3 * k + 3) :: 0 :: 0 :: 0 :: tail

def B3 (k : Nat) (tail : List Nat) : List Nat :=
  0 :: 3 :: 3 :: 0 :: 0 :: (3 * k + 3) :: 3 :: 0 :: tail

def B0 (k : Nat) (tail : List Nat) : List Nat :=
  0 :: 3 :: 3 :: 0 :: 0 :: (3 * k + 3) :: 0 :: 0 :: 0 :: tail

def SubStep (c : Nat) (S S' : List Nat) : Prop :=
  ∀ R_bot : List Nat,
    (cfg_F (0 :: S) (9 :: R_bot)) [target_tm]⊢^{c}
    (cfg_AR (0 :: 0 :: 0 :: 0 :: 0 :: S') (0 :: R_bot))

def TopStep (c : Nat) (S S' : List Nat) : Prop :=
  (cfg_F (0 :: S) [5]) [target_tm]⊢^{c} (cfg_F (0 :: S') [5])

def SubHalt (c : Nat) (S : List Nat) : Prop :=
  ∀ R_bot : List Nat,
    ∃ cfg, ((cfg_F (0 :: S) (9 :: R_bot)) [target_tm]⊢^{c} cfg) ∧ (step target_tm cfg).isNone

theorem exit_sub (W : List Nat) (R_bot : List Nat) :
    (cfg_AR W (10 :: R_bot)) [target_tm]⊢^{10} (cfg_AR (0 :: 0 :: 0 :: 0 :: 0 :: W) (0 :: R_bot)) := by
  simpa using rule_AR_step2_all W R_bot 0 5

theorem exit_top (W : List Nat) :
    (cfg_AR W [6]) [target_tm]⊢^{24} (cfg_F (0 :: W) [5]) := by
  refine countedPrepend (rule_AR_step2_all W [] 0 3) (by omega) ?_
  dsimp [List.replicate]
  refine countedPrepend ((rule_AR_zero_zero (0 :: 0 :: W) [])) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: W) [] 1)) (by omega) ?_
  try dsimp [bumpHead, bump]
  exact_counted (rule_AR_one_zero (0 :: W) [1])

theorem subStep_A_any (U : List Nat) :
    SubStep 56 (6 :: 0 :: 0 :: 0 :: U) (0 :: 3 :: 3 :: 0 :: 0 :: U) := by
  intro R_bot
  refine countedPrepend ((rule_F_zero_add_two (0 :: 0 :: 0 :: U) (9 :: R_bot) 4)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: 0 :: U) (0 :: 10 :: R_bot) 2)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: 0 :: U) (2 :: 10 :: R_bot) 0)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_zero_zero (0 :: 0 :: 0 :: U) (4 :: 10 :: R_bot))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two (3 :: 0 :: 0 :: U) (10 :: R_bot) 3)) (by omega) ?_
  refine countedPrepend ((rule_AR_add_two (0 :: 3 :: 0 :: 0 :: U) (10 :: R_bot) 1)) (by omega) ?_
  refine countedPrepend ((rule_AR_one_cons (0 :: 0 :: 3 :: 0 :: 0 :: U) R_bot 10)) (by omega) ?_
  refine countedPrepend ((rule_AR_zero_zero (0 :: 3 :: 0 :: 0 :: U) (11 :: R_bot))) (by omega) ?_
  try dsimp [bumpHead, bump]
  simpa using rule_AR_step2_all (3 :: 3 :: 0 :: 0 :: U) R_bot 0 6

theorem subStep_A3 (k : Nat) (tail : List Nat) : SubStep 56 (A3 k tail) (B3 k tail) :=
  subStep_A_any ((3 * k + 3) :: 3 :: 0 :: tail)

theorem subStep_A0 (k : Nat) (tail : List Nat) : SubStep 56 (A0 k tail) (B0 k tail) :=
  subStep_A_any ((3 * k + 3) :: 0 :: 0 :: 0 :: tail)

theorem top_A_to_B (U : List Nat) :
    (cfg_F (0 :: 6 :: 0 :: 0 :: 0 :: U) [5]) [target_tm]⊢^{70}
    (cfg_F (0 :: 0 :: 3 :: 3 :: 0 :: 0 :: U) [5]) := by
  refine countedPrepend ((rule_F_zero_add_two (0 :: 0 :: 0 :: U) [5] 4)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: 0 :: U) [0, 6] 2)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: 0 :: U) [2, 6] 0)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_zero_zero (0 :: 0 :: 0 :: U) [4, 6])) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two (3 :: 0 :: 0 :: U) [6] 3)) (by omega) ?_
  refine countedPrepend ((rule_AR_add_two (0 :: 3 :: 0 :: 0 :: U) [6] 1)) (by omega) ?_
  refine countedPrepend ((rule_AR_one_cons (0 :: 0 :: 3 :: 0 :: 0 :: U) [] 6)) (by omega) ?_
  refine countedPrepend ((rule_AR_zero_zero (0 :: 3 :: 0 :: 0 :: U) [7])) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend (rule_AR_step2_all (3 :: 3 :: 0 :: 0 :: U) [] 0 4) (by omega) ?_
  dsimp [List.replicate]
  refine countedPrepend ((rule_AR_zero_zero (0 :: 0 :: 0 :: 3 :: 3 :: 0 :: 0 :: U) [])) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: 3 :: 3 :: 0 :: 0 :: U) [] 1)) (by omega) ?_
  try dsimp [bumpHead, bump]
  exact_counted (rule_AR_one_zero (0 :: 0 :: 3 :: 3 :: 0 :: 0 :: U) [1])

theorem step_B_prefix (V : List Nat) (d₀ : Nat) (R_rest : List Nat) :
    (cfg_F (0 :: 0 :: 3 :: 3 :: 0 :: 0 :: V) (d₀ :: R_rest)) [target_tm]⊢^{40}
    (cfg_F (0 :: 0 :: V) (9 :: 1 :: d₀ :: R_rest)) := by
  refine countedPrepend ((rule_F_zero_zero (3 :: 3 :: 0 :: 0 :: V) (d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_F_add_three (3 :: 0 :: 0 :: V) (0 :: d₀ :: R_rest) 2)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_F_two (3 :: 0 :: 0 :: V) (0 :: 1 :: d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: V) (1 :: 1 :: d₀ :: R_rest) 3)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: V) (3 :: 1 :: d₀ :: R_rest) 1)) (by omega) ?_
  try dsimp [bumpHead, bump]
  exact_counted (rule_AR_one_zero (0 :: 0 :: V) (5 :: 1 :: d₀ :: R_rest))

theorem step_B0_core (k : Nat) (tail : List Nat) (d₀ : Nat) (R_rest : List Nat) :
    (cfg_F (0 :: B0 k tail) (d₀ :: R_rest)) [target_tm]⊢^{14*k+122}
    (cfg_AR (A3 (k + 1) tail) ((d₀ + 1) :: R_rest)) := by
  unfold B0
  refine countedPrepend (step_B_prefix ((3 * k + 3) :: 0 :: 0 :: 0 :: tail) d₀ R_rest) (by omega) ?_
  refine countedPrepend ((rule_F_zero_zero ((3 * k + 3) :: 0 :: 0 :: 0 :: tail) (9 :: 1 :: d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump]
  have hk1 : 3 * k + 3 + 1 + 1 = 3 * (k + 1) + 2 := by omega
  rw [hk1]
  refine countedPrepend (rule_F_step3_all (0 :: 0 :: 0 :: tail) (0 :: 9 :: 1 :: d₀ :: R_rest) 2 (k + 1)) (by omega) ?_
  rw [stepF3Right_succ k (0 :: 9 :: 1 :: d₀ :: R_rest)]
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_F_two (0 :: 0 :: 0 :: tail)
    (0 :: (List.replicate k 1 ++ (1 :: 9 :: 1 :: d₀ :: R_rest))))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: 0 :: tail)
    (1 :: (List.replicate k 1 ++ (1 :: 9 :: 1 :: d₀ :: R_rest))) 0)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_zero_zero (0 :: 0 :: tail)
    (3 :: (List.replicate k 1 ++ (1 :: 9 :: 1 :: d₀ :: R_rest))))) (by omega) ?_
  try dsimp [bumpHead, bump]
  have h_rep : List.replicate k 1 ++ (1 :: 9 :: 1 :: d₀ :: R_rest) =
      List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [h_rep]
  refine countedPrepend (rule_AR_step2_all (3 :: 0 :: tail)
    (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest)) 0 2) (by omega) ?_
  dsimp [List.replicate]
  refine countedPrepend (rule_AR_zero_ones_all (k + 1) 0 (3 :: 0 :: tail) (9 :: 1 :: d₀ :: R_rest)) (by omega) ?_
  rw [Nat.zero_add]
  refine countedPrepend ((rule_AR_zero_zero ((3 * (k + 1)) :: 3 :: 0 :: tail) (9 :: 1 :: d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend (rule_AR_step2_all ((3 * (k + 1) + 3) :: 3 :: 0 :: tail) (1 :: d₀ :: R_rest) 0 5) (by omega) ?_
  dsimp [List.replicate]
  refine countedPrepend (rule_AR_zero_ones_all 1 0 (0 :: 0 :: 0 :: (3 * (k + 1) + 3) :: 3 :: 0 :: tail) (d₀ :: R_rest)) (by omega) ?_
  try dsimp
  refine countedPrepend ((rule_AR_zero_zero
    (3 :: 0 :: 0 :: 0 :: (3 * (k + 1) + 3) :: 3 :: 0 :: tail) (d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump, A3]
  try exact_counted ReachesIn.zero _ _

theorem step_B3_pre (k : Nat) (tail : List Nat) (d₀ : Nat) (R_rest : List Nat) :
    (cfg_F (0 :: B3 k tail) (d₀ :: R_rest)) [target_tm]⊢^{5*k+80}
    (cfg_F (0 :: tail) (9 :: (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest)))) := by
  unfold B3
  refine countedPrepend (step_B_prefix ((3 * k + 3) :: 3 :: 0 :: tail) d₀ R_rest) (by omega) ?_
  refine countedPrepend ((rule_F_zero_zero ((3 * k + 3) :: 3 :: 0 :: tail) (9 :: 1 :: d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump]
  have hk1 : 3 * k + 3 + 1 + 1 = 3 * (k + 1) + 2 := by omega
  rw [hk1]
  refine countedPrepend (rule_F_step3_all (3 :: 0 :: tail) (0 :: 9 :: 1 :: d₀ :: R_rest) 2 (k + 1)) (by omega) ?_
  rw [stepF3Right_succ k (0 :: 9 :: 1 :: d₀ :: R_rest)]
  try dsimp [bumpHead, bump]
  have h_rep : List.replicate k 1 ++ (1 :: 9 :: 1 :: d₀ :: R_rest) =
      List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [h_rep]
  refine countedPrepend ((rule_F_two (3 :: 0 :: tail)
    (0 :: (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest))))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: tail)
    (1 :: (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest))) 3)) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend ((rule_AR_add_two_zero (0 :: tail)
    (3 :: (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest))) 1)) (by omega) ?_
  try dsimp [bumpHead, bump]
  exact_counted (rule_AR_one_zero (0 :: tail)
    (5 :: (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest))))

theorem step_B3_post (k : Nat) (tail' : List Nat) (d₀ : Nat) (R_rest : List Nat) :
    (cfg_AR (0 :: 0 :: 0 :: 0 :: 0 :: tail') (0 :: (List.replicate (k + 1) 1 ++ (9 :: 1 :: d₀ :: R_rest))))
      [target_tm]⊢^{9*k+42}
    (cfg_AR (A0 (k + 1) tail') ((d₀ + 1) :: R_rest)) := by
  refine countedPrepend (rule_AR_zero_ones_all (k + 1) 0 (0 :: 0 :: 0 :: tail') (9 :: 1 :: d₀ :: R_rest)) (by omega) ?_
  rw [Nat.zero_add]
  refine countedPrepend ((rule_AR_zero_zero ((3 * (k + 1)) :: 0 :: 0 :: 0 :: tail') (9 :: 1 :: d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump]
  refine countedPrepend (rule_AR_step2_all ((3 * (k + 1) + 3) :: 0 :: 0 :: 0 :: tail') (1 :: d₀ :: R_rest) 0 5) (by omega) ?_
  dsimp [List.replicate]
  refine countedPrepend (rule_AR_zero_ones_all 1 0 (0 :: 0 :: 0 :: (3 * (k + 1) + 3) :: 0 :: 0 :: 0 :: tail') (d₀ :: R_rest)) (by omega) ?_
  try dsimp
  refine countedPrepend ((rule_AR_zero_zero
    (3 :: 0 :: 0 :: 0 :: (3 * (k + 1) + 3) :: 0 :: 0 :: 0 :: tail') (d₀ :: R_rest))) (by omega) ?_
  try dsimp [bumpHead, bump, A0]
  try exact_counted ReachesIn.zero _ _

theorem subStep_B0 (k : Nat) (tail : List Nat) : SubStep (14*k+132) (B0 k tail) (A3 (k + 1) tail) := by
  intro R_bot
  exact_counted ReachesIn.trans (step_B0_core k tail 9 R_bot) (exit_sub (A3 (k + 1) tail) R_bot)

theorem topStep_A0 (k : Nat) (tail : List Nat) : TopStep (14*k+216) (A0 k tail) (A3 (k + 1) tail) := by
  refine countedPrepend (top_A_to_B ((3 * k + 3) :: 0 :: 0 :: 0 :: tail)) (by omega) ?_
  exact_counted ReachesIn.trans (step_B0_core k tail 5 []) (exit_top (A3 (k + 1) tail))

theorem subStep_B3 (k : Nat) {tail tail' : List Nat} {c : Nat} (h : SubStep c tail tail') :
    SubStep (c+14*k+132) (B3 k tail) (A0 (k + 1) tail') := by
  intro R_bot
  refine countedPrepend (step_B3_pre k tail 9 R_bot) (by omega) ?_
  refine countedPrepend (h (List.replicate (k + 1) 1 ++ (9 :: 1 :: 9 :: R_bot))) (by omega) ?_
  exact_counted ReachesIn.trans (step_B3_post k tail' 9 R_bot) (exit_sub (A0 (k + 1) tail') R_bot)

theorem topStep_A3 (k : Nat) {tail tail' : List Nat} {c : Nat} (h : SubStep c tail tail') :
    TopStep (c+14*k+216) (A3 k tail) (A0 (k + 1) tail') := by
  refine countedPrepend (top_A_to_B ((3 * k + 3) :: 3 :: 0 :: tail)) (by omega) ?_
  refine countedPrepend (step_B3_pre k tail 5 []) (by omega) ?_
  refine countedPrepend (h (List.replicate (k + 1) 1 ++ [9, 1, 5])) (by omega) ?_
  exact_counted ReachesIn.trans (step_B3_post k tail' 5 []) (exit_top (A0 (k + 1) tail'))

theorem subHalt_B3 (k : Nat) {tail : List Nat} {c : Nat} (h : SubHalt c tail) :
    SubHalt (c+5*k+80) (B3 k tail) := by
  intro R_bot
  obtain ⟨cfg, h_steps, h_none⟩ := h (List.replicate (k + 1) 1 ++ (9 :: 1 :: 9 :: R_bot))
  exact ⟨cfg, countedCast (ReachesIn.trans (step_B3_pre k tail 9 R_bot) h_steps) (by omega), h_none⟩

theorem topHalt_A3 (k : Nat) {tail : List Nat} {c : Nat} (h : SubHalt c tail) :
    ∃ cfg, ((cfg_F (0 :: A3 k tail) [5]) [target_tm]⊢^{c+5*k+150} cfg) ∧ (step target_tm cfg).isNone := by
  obtain ⟨cfg, h_steps, h_none⟩ := h (List.replicate (k + 1) 1 ++ [9, 1, 5])
  refine ⟨cfg, ?_, h_none⟩
  refine countedPrepend (top_A_to_B ((3 * k + 3) :: 3 :: 0 :: tail)) (by omega) ?_
  exact_counted ReachesIn.trans (step_B3_pre k tail 5 []) h_steps

def countedAlgebra : F067Cost.Algebra (List Nat) where
  A3 := A3
  A0 := A0
  B3 := B3
  B0 := B0
  Sub := SubStep
  Top := TopStep
  SubHalt := SubHalt
  TopHalt := fun c s => ∃ cfg, ((cfg_F (0 :: s) [5]) [target_tm]⊢^{c} cfg) ∧ (step target_tm cfg).isNone
  top_trans := by
    intro a b s t u h1 h2
    exact ReachesIn.trans h1 h2
  top_halt_trans := by
    intro a b s t h1 h2
    obtain ⟨cfg, hsteps, hnone⟩ := h2
    exact ⟨cfg, ReachesIn.trans h1 hsteps, hnone⟩
  subA3 := subStep_A3
  subA0 := subStep_A0
  subB0 := subStep_B0
  subB3 := fun k {_ _ _} h => subStep_B3 k h
  topA0 := topStep_A0
  topA3 := fun k {_ _ _} h => topStep_A3 k h
  sub_haltB3 := fun k {_ _} h => subHalt_B3 k h
  top_haltA3 := fun k {_ _} h => topHalt_A3 k h

#print axioms countedAlgebra
#print axioms subStep_B0
#print axioms topHalt_A3
end BB6.Agent3F067
