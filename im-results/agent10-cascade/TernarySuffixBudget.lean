import Std

namespace CascadeTernaryBudget

/-- Linear offset in the exact #746 reset coordinates. -/
def v (k : Nat) : Nat := 2*k+5

def Q (k : Nat) : Nat := 2^(k+4)+v k

/-- One whole level exit, including all preceding same-level even resets.
    a=0 for an even exit; a=t+1 for an odd exit. n=m+1. -/
structure Exit (k x l y n a : Nat) : Prop where
  npos : 1 ≤ n
  grow : k < l
  upper : l ≤ k+a+1
  eqn : 2^(n+a)*y = 3^a*(x+(2^n-1)*Q k)

/-- Exact ternary/dyadic decomposition, with the cumulative denominator split
    into the sum N of even-block depths and sum S of odd exponents. -/
structure Envelope (K T d k x N S B C : Nat) : Prop where
  lower : K ≤ k
  upper : k ≤ K+N+S
  eqn : 2^(N+S)*x = d*3^(T+S)+B*2^K+C
  small : C ≤ 3^S*2^N*v k

private theorem pow23 (s : Nat) : 2^s ≤ 3^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

private theorem powpos (n : Nat) : 1 ≤ 2^n := by
  exact Nat.one_le_pow n 2 (by decide)

private theorem pow_split (K k : Nat) (h : K ≤ k) :
    2^(k+4) = 2^(k+4-K)*2^K := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- The correction term is bounded by one maximum offset and the total
    multiplicative budget. This bound holds for arbitrary exit count. -/
theorem small_step (N S C k l n a : Nat)
    (hc : C ≤ 3^S*2^N*v k) (hkl : k ≤ l) :
    3^a*(C+(2^n-1)*2^(N+S)*v k) ≤ 3^(S+a)*2^(N+n)*v l := by
  have hp : 2^(N+S) ≤ 3^S*2^N := by
    rw [Nat.pow_add, Nat.mul_comm (3^S) (2^N)]
    exact Nat.mul_le_mul_left _ (pow23 S)
  have hq : 2^(N+S)*v k ≤ 3^S*2^N*v k := Nat.mul_le_mul_right _ hp
  have hq' : (2^n-1)*(2^(N+S)*v k) ≤ (2^n-1)*(3^S*2^N*v k) :=
    Nat.mul_le_mul_left _ hq
  have hsum : C+(2^n-1)*2^(N+S)*v k ≤ (3^S*2^N*v k)*2^n := by
    rw [Nat.mul_assoc]
    calc
      _ ≤ (3^S*2^N*v k)+(2^n-1)*(3^S*2^N*v k) := Nat.add_le_add hc hq'
      _ = (1+(2^n-1))*(3^S*2^N*v k) := by rw [Nat.add_mul, Nat.one_mul]
      _ = (3^S*2^N*v k)*2^n := by
        have hn : 1+(2^n-1)=2^n := by have := powpos n; omega
        rw [hn, Nat.mul_comm]
  have hv : v k ≤ v l := by unfold v; omega
  calc
    _ ≤ 3^a*((3^S*2^N*v k)*2^n) := Nat.mul_le_mul_left _ hsum
    _ = (3^(S+a)*2^(N+n))*v k := by simp only [Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hv

/-- The base state immediately after the high-valuation exit. -/
theorem base (K T d : Nat) : Envelope K T d K (d*3^T) 0 0 0 0 := by
  constructor <;> simp

/-- Exact propagation across an arbitrary genuine level exit. -/
theorem extend (K T d k x N S B C l y n a : Nat)
    (h : Envelope K T d k x N S B C) (e : Exit k x l y n a) :
    Envelope K T d l y (N+n) (S+a)
      (3^a*(B+(2^n-1)*2^(N+S)*2^(k+4-K)))
      (3^a*(C+(2^n-1)*2^(N+S)*v k)) := by
  constructor
  · have := h.lower; have := e.grow; omega
  · have := h.upper; have := e.upper; have := e.npos; omega
  · have he : 2^((N+n)+(S+a)) = 2^(N+S)*2^(n+a) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [he, Nat.mul_assoc, e.eqn]
    have hp := pow_split K k h.lower
    calc
      _ = 3^a*(2^(N+S)*x+(2^n-1)*2^(N+S)*Q k) := by
        simp only [Nat.mul_add]; ac_rfl
      _ = 3^a*(d*3^(T+S)+B*2^K+C+(2^n-1)*2^(N+S)*(2^(k+4-K)*2^K+v k)) := by
        rw [h.eqn, Q, hp]
      _ = _ := by simp only [Nat.pow_add, Nat.mul_add, Nat.add_mul]; ac_rfl
  · exact small_step N S C k l n a h.small (Nat.le_of_lt e.grow)

/-- Every finite chain of level exits has the same aggregate bound. -/
inductive Chain (K x0 : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil : Chain K x0 K x0 0 0
  | snoc {k x N S l y n a : Nat} : Chain K x0 k x N S →
      Exit k x l y n a → Chain K x0 l y (N+n) (S+a)

theorem chain_envelope (K T d k x N S : Nat)
    (h : Chain K (d*3^T) k x N S) :
    ∃ B C, Envelope K T d k x N S B C := by
  induction h with
  | nil => exact ⟨0,0,base K T d⟩
  | snoc _ e ih =>
    obtain ⟨B,C,h⟩ := ih
    exact ⟨_,_,extend _ _ _ _ _ _ _ B C _ _ _ _ h e⟩

/-- Generic fatal equation transport. The two exact fatal shapes are
    obtained by taking j=3,u=2*k+3 or j=4,u=(2^w-1)*v k. -/
theorem fatal_identity (K T d k x N S B C j u : Nat)
    (h : Envelope K T d k x N S B C) (hd : 0 < d)
    (hf : x+u=2^(k+j)) :
    ∃ D, 0 < D ∧ D ≤ 2^(N+S+k+j-K) ∧
      d*3^(T+S)+C+2^(N+S)*u = D*2^K := by
  let P := 2^(N+S+k+j-K)
  have he : 2^(N+S)*2^(k+j) = P*2^K := by
    dsimp [P]
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have := h.lower
    omega
  have ht : d*3^(T+S)+B*2^K+C+2^(N+S)*u = P*2^K := by
    rw [← h.eqn, ← Nat.mul_add, hf, he]
  have ha : 0 < d*3^(T+S) := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have hb : B*2^K < P*2^K := by omega
  have hbp : B < P := by
    by_cases hn : B < P
    · exact hn
    · have hn : P ≤ B := by omega
      have := Nat.mul_le_mul_right (2^K) hn
      omega
  let D := P-B
  have hD : B+D=P := by dsimp [D]; omega
  refine ⟨D, by dsimp [D]; omega, by dsimp [D]; omega, ?_⟩
  rw [← hD, Nat.add_mul] at ht
  omega

/-- Deficit equation in a signed form, suitable for the final p-adic
    valuation argument. No assumption on the size of w is made. -/
theorem even_fatal_deficit (K T d k x N S B C w : Nat)
    (h : Envelope K T d k x N S B C)
    (hf : x+2^w*v k=Q k) :
    (2^(N+S+w)*v k : Nat) + d*3^(T+S)+B*2^K+C =
      2^(N+S+k+4-K)*2^K+2^(N+S)*v k := by
  have hp : 2^(N+S)*2^(k+4) = 2^(N+S+k+4-K)*2^K := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have := h.lower
    omega
  have he := congrArg (fun z : Nat => 2^(N+S)*z) hf
  simp only [Nat.mul_add, Q] at he
  rw [h.eqn, hp] at he
  rw [Nat.pow_add (a:=2) (N+S) w]
  rw [Nat.mul_assoc]
  omega

#print axioms small_step
#print axioms extend
#print axioms chain_envelope
#print axioms fatal_identity
#print axioms even_fatal_deficit

end CascadeTernaryBudget
