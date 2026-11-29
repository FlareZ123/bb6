import Lean
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321FiniteRepetition

/-- Second difference of a sequence sampled at word boundaries. -/
def curvature (v : Nat → Int) (j : Nat) : Int :=
  v (j+2)-2*v (j+1)+v j

/-- The affine recurrence multiplies each integral second difference by P. -/
theorem curvature_step (P Q K S : Int) (x v : Nat → Int) (j : Nat)
    (hx0 : x (j+1)=x j+S) (hx1 : x (j+2)=x (j+1)+S)
    (hv0 : v (j+1)=P*v j-Q*x j+K)
    (hv1 : v (j+2)=P*v (j+1)-Q*x (j+1)+K)
    (hv2 : v (j+3)=P*v (j+2)-Q*x (j+2)+K) :
    curvature v (j+1)=P*curvature v j := by
  unfold curvature
  rw [show j+1+2=j+3 by omega, show j+1+1=j+2 by omega]
  have h : v (j+3)-2*v (j+2)+v (j+1)=
      P*(v (j+2)-2*v (j+1)+v j)-Q*(x (j+2)-2*x (j+1)+x j) := by
    calc
      _ = (P*v (j+2)-Q*x (j+2)+K)-2*(P*v (j+1)-Q*x (j+1)+K)+(P*v j-Q*x j+K) := by
        rw [←hv2,←hv1,←hv0]
      _ = _ := by simp only [Int.mul_sub,Int.mul_add]; rw [show P*(2*v (j+1))=2*(P*v (j+1)) by ac_rfl, show Q*(2*x (j+1))=2*(Q*x (j+1)) by ac_rfl]; omega
  rw [h,show x (j+2)-2*x (j+1)+x j=0 by omega,Int.mul_zero,Int.sub_zero]

/-- No unbounded-sequence or periodicity hypothesis: only the finite prefix
    of n+2 actual repeats is required. -/
theorem curvature_pow (P Q K S : Int) (x v : Nat → Int) (n : Nat)
    (hx : ∀ j, j<n+2 → x (j+1)=x j+S)
    (hv : ∀ j, j<n+2 → v (j+1)=P*v j-Q*x j+K) :
    curvature v n=P^n*curvature v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := curvature_step P Q K S x v n (hx n (by omega))
      (hx (n+1) (by omega)) (hv n (by omega)) (hv (n+1) (by omega))
      (hv (n+2) (by omega))
    rw [h,ih (fun j hj=>hx j (by omega)) (fun j hj=>hv j (by omega)),Int.pow_succ]
    ac_rfl

/-- An explicit finite obstruction. If the initial curvature is nonzero, n+2
    consecutive copies require P^n ≤ 2(X₀+(n+2)S). -/
theorem finite_repetition_bound (P Q K S : Int) (x v : Nat → Int) (n : Nat)
    (hP : 2≤P) (hS : 0≤S)
    (hx : ∀ j, j<n+2 → x (j+1)=x j+S)
    (hv : ∀ j, j<n+2 → v (j+1)=P*v j-Q*x j+K)
    (hbox : ∀ j, j≤n+2 → 0≤v j ∧ v j≤x j)
    (hne : curvature v 0≠0) : P^n≤2*(x 0+(n+2:Int)*S) := by
  have hpow := curvature_pow P Q K S x v n hx hv
  have hxx : ∀ j, j≤n+2 → x j=x 0+(j:Int)*S := by
    intro j; induction j with
    | zero => simp
    | succ j ih => intro hj; rw [hx j (by omega),ih (by omega),Int.natCast_succ,Int.add_mul,Int.one_mul]; omega
  have h0 := hbox n (by omega)
  have h1 := hbox (n+1) (by omega)
  have h2 := hbox (n+2) (by omega)
  have hxn := hx n (by omega)
  have hxn1 := hx (n+1) (by omega)
  rw [show n+1+1=n+2 by omega] at hxn1
  have hupper : curvature v n≤2*x (n+2) := by unfold curvature; omega
  have hlower : -(2*x (n+2))≤curvature v n := by unfold curvature; omega
  have hp : 0≤P^n := Int.pow_nonneg (by omega)
  have hbound : P^n≤2*x (n+2) := by
    by_cases he : 0<curvature v 0
    · have hm := Int.mul_le_mul_of_nonneg_left (show 1≤curvature v 0 by omega) hp
      rw [Int.mul_one,←hpow] at hm
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show curvature v 0≤-1 by omega) hp
      rw [Int.mul_neg,Int.mul_one,←hpow] at hm
      omega
  rw [hxx (n+2) (by omega)] at hbound
  simpa using hbound

/-- A fractional stationary first difference also rules out zero curvature.
This is the exact arithmetic test for mixed even-period words. -/
theorem nonintegral_curvature_nonzero (P Q K S : Int) (x v : Nat → Int)
    (hx : x 1=x 0+S)
    (hv0 : v 1=P*v 0-Q*x 0+K)
    (hv1 : v 2=P*v 1-Q*x 1+K)
    (hn : (Q*S)%(P-1)≠0) : curvature v 0≠0 := by
  intro he
  unfold curvature at he
  simp at he
  have h : Q*S=(P-1)*(v 1-v 0) := by
    rw [hv1,hx] at he
    have h0 := hv0
    simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.one_mul] at he ⊢
    omega
  exact hn (by rw [h,Int.mul_emod_right])

/-- The first second difference is automatically nonzero for odd binary
    periods on the authentic residue class. -/
theorem odd_curvature_nonzero (P Q K S : Int) (x v : Nat → Int)
    (_hx : x 1=x 0+S)
    (hv0 : v 1=P*v 0-Q*x 0+K)
    (hv1 : v 2=P*v 1-Q*x 1+K)
    (hP : P%3=2) (hQ : Q%3=0) (hK : K%3=0)
    (hn : v 0%3≠0) : curvature v 0≠0 := by
  have hvmod (u z : Int) : (P*u-Q*z+K)%3=(2*(u%3))%3 := by
    rw [Int.add_emod,Int.sub_emod,Int.mul_emod P u,Int.mul_emod Q z,hP,hQ,hK]
    simp
  have h1 := hvmod (v 0) (x 0)
  have h2 := hvmod (v 1) (x 1)
  rw [←hv0] at h1
  rw [←hv1] at h2
  intro he
  unfold curvature at he
  simp at he
  have h3 : (v 2-2*v 1+v 0)%3=0 := by rw [he]; decide
  rw [Int.add_emod,Int.sub_emod,Int.mul_emod] at h3
  omega

#print axioms curvature_pow
#print axioms finite_repetition_bound
#print axioms nonintegral_curvature_nonzero
#print axioms odd_curvature_nonzero
end BB6.Agent2F321FiniteRepetition
