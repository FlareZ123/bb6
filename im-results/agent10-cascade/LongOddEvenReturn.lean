import EvenReturnBudget

namespace CascadeFastReturn
open CascadeBitSweep
open Agent7EvenParentFatal

private theorem power_ratio (v t : Nat) (hv : 32≤v) :
    8*2^t*(v+2*t+4)≤9*3^t*v := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    have hlin : 2*(v+2*(t+1)+4)≤3*(v+2*t+4) := by omega
    calc
      8*2^(t+1)*(v+2*(t+1)+4) = (8*2^t)*(2*(v+2*(t+1)+4)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (8*2^t)*(3*(v+2*t+4)) := Nat.mul_le_mul_left _ hlin
      _ = 3*(8*2^t*(v+2*t+4)) := by ac_rfl
      _ ≤ 3*(9*3^t*v) := Nat.mul_le_mul_left _ ih
      _ = 9*3^(t+1)*v := by rw [Nat.pow_succ]; ac_rfl

/-- One positive-residue numerator update reaches two thirds of the new seam.
Two successive updates overshoot the seam, without any valuation/depth bound. -/
theorem odd_numerator_seam_growth (v u t m A B : Nat)
    (hv : 32≤v) (hu : u≤v+2*t+4) (hA : 0<A) :
    let P := 3^(t+1)*(B+A*(2^(m+1)-1)*v)
    let A' := A*2^(m+t+2)
    3*P≥2*A'*u ∧ (3*B≥2*A*v → P>A'*u) := by
  let M := 2^m
  let T := 2^t
  let S := 3^t
  have hM : 1≤M := Nat.one_le_pow _ _ (by decide)
  have hS : 0<S := Nat.pow_pos (by decide)
  have hratio : 8*T*u≤9*S*v := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (power_ratio v t hv)
  have hm : 2^(m+1)=2*M := by rw [Nat.pow_succ]; dsimp [M]; omega
  have hp : 2^(m+t+2)=4*M*T := by
    rw [show m+t+2=2+m+t by omega,Nat.pow_add,Nat.pow_add]
    rfl
  let Q := B+A*(2*M-1)*v
  have hQ : A*M*v≤Q := by
    have hmul := Nat.mul_le_mul_right v (Nat.mul_le_mul_left A (show M≤2*M-1 by omega))
    dsimp [Q]; omega
  have hr1 := Nat.mul_le_mul_left (9*S) hQ
  have hr2 := Nat.mul_le_mul_left (A*M) hratio
  have hfirst : 8*A*M*T*u≤9*S*Q := by
    calc
      _ = (A*M)*(8*T*u) := by ac_rfl
      _ ≤ (A*M)*(9*S*v) := hr2
      _ = (9*S)*(A*M*v) := by ac_rfl
      _ ≤ _ := hr1
  constructor
  · change 2*(A*2^(m+t+2))*u≤3*(3^(t+1)*(B+A*(2^(m+1)-1)*v))
    rw [hm,hp,Nat.pow_succ]
    change 2*(A*(4*M*T))*u≤3*((S*3)*Q)
    calc
      _ = 8*A*M*T*u := by ac_rfl
      _ ≤ 9*S*Q := hfirst
      _ = _ := by ac_rfl
  · intro hb
    have hmul : 3*Q≥5*A*M*v := by
      have hsplit : A*(2*M-1)*v+A*v=2*(A*M*v) := by
        calc
          _ = A*((2*M-1)+1)*v := by rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
          _ = _ := by rw [show (2*M-1)+1=2*M by omega]; ac_rfl
      have h3Q : 3*Q=3*B+3*(A*(2*M-1)*v) := by dsimp [Q]; rw [Nat.mul_add]
      omega
    have hpos : 0<S*v := Nat.mul_pos hS (by omega)
    have hstrict : 4*T*u<5*S*v := by omega
    have hproduct := Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos hA (by omega : 0<M))
    have hbound := Nat.mul_le_mul_left S hmul
    change A*2^(m+t+2)*u < 3^(t+1)*(B+A*(2^(m+1)-1)*v)
    rw [hm,hp,Nat.pow_succ]
    change A*(4*M*T)*u<(S*3)*Q
    calc
      _ = (A*M)*(4*T*u) := by ac_rfl
      _ < (A*M)*(5*S*v) := hproduct
      _ = S*(5*A*M*v) := by ac_rfl
      _ ≤ S*(3*Q) := hbound
      _ = _ := by ac_rfl

/-- The exact numerator is unique when its size is below the original precision. -/
theorem positive_numerator_unique (a C D B E : Nat)
    (hb : B<2^a) (he : E<2^a)
    (h : 2^a*C+B=2^a*D+E) : B=E := by
  have hm := congrArg (fun z : Nat => z%(2^a)) h
  simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt he] using hm

/-- A normalized even-return resonance is impossible if an exact positive
numerator already exceeds the seam and still fits inside the precision. -/
theorem excess_numerator_no_even (a H k x C B q n : Nat)
    (hH : H≤a) (ha : a≤k+4)
    (hb : 2^H*(2*k+5)<B) (hB : B<2^a)
    (hsize : (B+2^H*(2*k+5))*(2*(2*k+5)+1)<2^a)
    (hdec : 2^H*x=2^a*C+B)
    (hqlo : 2*k+5<q) (hqhi : q≤2*(2*k+5))
    (heq : x+2^n*q=2^(k+4)+(2*k+5)) : False := by
  have hpow : 2^a=2^H*2^(a-H) := by
    rw [←Nat.pow_add,show H+(a-H)=a by omega]
  have hd1 : 2^H∣2^a*C := by
    refine ⟨2^(a-H)*C,?_⟩
    rw [hpow,Nat.mul_assoc]
  obtain ⟨b,hb'⟩ := (Nat.dvd_add_iff_right hd1).2 (show 2^H∣2^a*C+B from ⟨x,hdec.symm⟩)
  have hxs : x=2^(a-H)*C+b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    rw [hdec,hpow,hb',Nat.mul_add,Nat.mul_assoc]
  have hv : 2*k+5<b := by
    by_cases ht : b≤2*k+5
    · have hle := Nat.mul_le_mul_left (2^H) ht
      omega
    · omega
  have hsize' : (b+(2*k+5))*(2*(2*k+5)+1)<2^(a-H) := by
    have hs : 2^H*((b+(2*k+5))*(2*(2*k+5)+1))<2^H*2^(a-H) := by
      rw [←hpow,←Nat.mul_assoc,Nat.mul_add,←hb']
      exact hsize
    by_cases ht : 2^(a-H)≤(b+(2*k+5))*(2*(2*k+5)+1)
    · have hle := Nat.mul_le_mul_left (2^H) ht
      omega
    · omega
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 (show a-H≤k+4 by omega)
  rw [hxs,hY] at heq
  have hres := dyadic_even_return_resonance (a-H) n b (2*k+5) q C Y
    (by omega) (by omega) hqlo hqhi hsize' heq
  omega

#print axioms odd_numerator_seam_growth
#print axioms positive_numerator_unique
#print axioms excess_numerator_no_even
end CascadeFastReturn
