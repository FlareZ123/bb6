import Std

/- Exact integer map from pinned upstream Map.v, copied branch-for-branch.
   This module is arithmetic only; no cross-assistant semantic equivalence is assumed. -/
namespace H272RankBound

def aStep (a b : Int) : Option (Int × Int × Int) :=
  if b = a+3 then none
  else if a+3 < b then some (2*a+6, b-a-3, -30*a+18)
  else if b = 1 then
    if a % 4 = 2 then some (6, a+7, 2*a*a+39*a+354)
    else some (22, a-2, 2*a*a+39*a+250)
  else if b = 3 then
    if a % 4 = 2 then some (6, a+13, 2*a*a+63*a+774)
    else some (a+8, 2, a+136)
  else if b % 2 = 1 then
    if b = a+1 then some (6, a+b+2, 8*a*a+30*a+174)
    else if (a-b+5) % 4 = 2 then some (a-b+11, 2*b-4, 4*b*(a+b)-11*a+29*b+13)
    else some (a-b+19, 2*b-8, 4*b*(a+b)-19*a+37*b-29)
  else if (a-b) % 4 = 2 then some (6, a+b+7, 2*a*a+6*b*b+39*a-9*b+378)
  else some (22, a+b-2, 2*a*a+6*b*b+39*a-9*b+274)

def Inv (a b : Int) : Prop := a % 2 = 0 ∧ 6 ≤ a ∧ 1 ≤ b

inductive Reach : Int → Int → Int → Int → Int → Int → Prop where
  | refl (a b : Int) : Reach a b a b 0 0
  | step {a b a₁ b₁ r a₂ b₂ n s : Int} :
      aStep a b = some (a₁, b₁, r) → Reach a₁ b₁ a₂ b₂ n s →
      Reach a b a₂ b₂ (1+n) (r+s)

theorem step_rank {a b a₁ b₁ r : Int} (h : aStep a b = some (a₁,b₁,r)) :
    a+b+3 ≤ a₁+b₁ := by
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals omega

theorem step_inv {a b a₁ b₁ r : Int} (hi : Inv a b)
    (h : aStep a b = some (a₁,b₁,r)) : Inv a₁ b₁ := by
  obtain ⟨ha₂,ha,hb⟩ := hi
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals unfold Inv
  all_goals omega

theorem reach_rank {a b a₁ b₁ n r : Int} (h : Reach a b a₁ b₁ n r) :
    0 ≤ n ∧ a+b+3*n ≤ a₁+b₁ := by
  induction h with
  | refl => omega
  | step hs _ ih => have := step_rank hs; omega

-- 2^91, which strictly exceeds the certified terminal rank.
def M : Int := 2475880078570760549798248448
-- 2^187 = 32 M^2, a uniform upper bound for every residual cost.
def K : Int := 196159429230833773869868419475239575503198607639501078528

theorem step_cost_bound {a b a₁ b₁ r : Int} (hi : Inv a b) (hm : a+b ≤ M)
    (h : aStep a b = some (a₁,b₁,r)) : r ≤ K := by
  obtain ⟨_, ha, hb⟩ := hi
  have hma : a ≤ M := by omega
  have hmb : b ≤ M := by omega
  have hM : 0 ≤ M := by decide
  have haa : a*a ≤ M*M := Int.le_trans (Int.mul_le_mul_of_nonneg_right hma (by omega))
    (Int.mul_le_mul_of_nonneg_left hma hM)
  have hbb : b*b ≤ M*M := Int.le_trans (Int.mul_le_mul_of_nonneg_right hmb (by omega))
    (Int.mul_le_mul_of_nonneg_left hmb hM)
  have hba : b*a ≤ M*M := Int.le_trans (Int.mul_le_mul_of_nonneg_right hmb (by omega))
    (Int.mul_le_mul_of_nonneg_left hma hM)
  unfold M at hma hmb haa hbb hba
  unfold K
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals try simp only [Int.mul_add, Int.mul_assoc] at h
  all_goals omega

theorem reach_cost_bound {a b a₁ b₁ n r : Int} (h : Reach a b a₁ b₁ n r)
    (hi : Inv a b) (hm : a₁+b₁ ≤ M) : r ≤ n*K := by
  induction h with
  | refl => simp
  | @step a b a₁ b₁ r a₂ b₂ n s hs ht ih =>
    have hn := reach_rank ht
    have hr := step_rank hs
    have hi₁ := step_inv hi hs
    have hm₀ : a+b ≤ M := by omega
    have hc := step_cost_bound hi hm₀ hs
    have htail := ih hi₁ hm
    simp only [Int.add_mul]
    omega

def haltA : Int := 1083197534374707740536733690

-- The exact equation is upstream Map.v:halts_of_Reach, not asserted here.
-- A halt endpoint and that equation suffice, without a certified count or modular cost.
theorem bounded_halt_cost {n r : Int} {st : Nat}
    (h : Reach 6 1 haltA (haltA+3) n r)
    (clock : 6*(st : Int) = 6*35 + 2*(haltA*haltA-36) + r +
      6*(haltA*haltA+7*haltA+41)) : st+2 ≤ 2^280 := by
  have hM : haltA+(haltA+3) ≤ M := by decide
  have hn := reach_rank h
  have hc := reach_cost_bound h (by unfold Inv; decide) hM
  have hnM : n ≤ M := by omega
  have hK : 0 ≤ K := by decide
  have htot := Int.le_trans hc (Int.mul_le_mul_of_nonneg_right hnM hK)
  unfold M K at htot
  unfold haltA at clock
  omega

#print axioms step_rank
#print axioms step_inv
#print axioms reach_rank
#print axioms step_cost_bound
#print axioms reach_cost_bound
#print axioms bounded_halt_cost

end H272RankBound
