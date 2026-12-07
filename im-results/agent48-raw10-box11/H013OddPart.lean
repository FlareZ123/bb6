import H013MixedPhase

namespace H013Separator

/-- At E, every leading even iteration halves s-2 exactly.
The odd part determines whether the final transition to C0 is safe.
This admits values arbitrarily close to the full binary range, rather
than requiring the earlier uniform quarter-range bound. -/
theorem controlFinish_e_oddpart_safe (m k r : Nat)
    (ho : m%2=1) (hm : m+5<2^r) :
    (controlFinish (.stable .e) (aExceptionBits (2+2^k*m) (k+r))).isStableSafe := by
  induction k with
  | zero =>
    cases r with
    | zero => simp at hm
    | succ r =>
      have hf : (2+m)/2+1<2^r := by rw [Nat.pow_succ] at hm; omega
      have hp : ¬ (2+m)%2=0 := by omega
      have hc : (2+m)/2+1+1<2^r := by rw [Nat.pow_succ] at hm; omega
      simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add]
      rw [controlFinish_e_carry _ _ hf]
      simp only [hp,ite_false]
      exact controlFinish_c0_aBits_safe _ _ hc
  | succ k ih =>
    have hp : (2+2^(k+1)*m)%2=0 := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    have hd : (2+2^(k+1)*m)/2+1=2+2^k*m := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    have hh := Nat.mul_lt_mul_of_pos_left hm (Nat.two_pow_pos k)
    rw [Nat.mul_add,← Nat.pow_add] at hh
    have h5 : 2≤2^k*5 := by
      have hp := Nat.two_pow_pos k
      omega
    have hf : (2+2^(k+1)*m)/2+1<2^(k+r) := by
      rw [hd]; omega
    rw [show k+1+r=(k+r)+1 by omega,controlFinish_e_carry _ _ hf]
    rw [if_pos hp,hd]
    exact ih

/-- The immediate odd case only excludes the top two odd binary
values. -/
theorem controlFinish_e_odd_safe (s n : Nat)
    (hs : 2<s) (ho : s%2=1) (h : s+3<2^n) :
    (controlFinish (.stable .e) (aExceptionBits s n)).isStableSafe := by
  have H := controlFinish_e_oddpart_safe (s-2) 0 n (by omega) (by omega)
  simpa [show 2+(s-2)=s by omega] using H


theorem controlFinish_unit_all_ones (k n : Nat) (odd : Bool) :
    controlFinish (unitDormant k odd) (aExceptionBits (2^n-1) n)=
      unitDormant (k+n) odd := by
  induction n generalizing k with
  | zero => simp [aExceptionBits,controlFinish_nil]
  | succ n ih =>
    have hp : ¬ (2^(n+1)-1)%2=0 := by
      rw [Nat.pow_succ]
      have h := Nat.two_pow_pos n
      omega
    have hd : (2^(n+1)-1)/2=2^n-1 := by
      rw [Nat.pow_succ]
      have h := Nat.two_pow_pos n
      omega
    simp only [aExceptionBits,hp,ite_false,hd]
    rw [controlFinish_step]
    have he : controlStep (unitDormant k odd) .second (aExceptionBits (2^n-1) n)=
        (unitDormant (k+1) odd,aExceptionBits (2^n-1) n) := by
      simp [controlStep,unitDormant,NetView.fNext,NetView.push,List.replicate_succ]
    rw [he,ih]
    congr 1
    omega

theorem controlFinish_c0_all_ones (n : Nat) :
    controlFinish (.stable .c0) (aExceptionBits (2^n-1) n)=.stable .c0 := by
  induction n with
  | zero => simp [aExceptionBits,controlFinish_nil]
  | succ n ih =>
    have hp : ¬ (2^(n+1)-1)%2=0 := by
      rw [Nat.pow_succ]
      have h := Nat.two_pow_pos n
      omega
    have hd : (2^(n+1)-1)/2=2^n-1 := by
      rw [Nat.pow_succ]
      have h := Nat.two_pow_pos n
      omega
    simp only [aExceptionBits,hp,ite_false,hd]
    rw [controlFinish_step]
    exact ih

theorem controlFinish_c0_bits_iff (s n : Nat) (hs : s<2^n) :
    (controlFinish (.stable .c0) (aExceptionBits s n)).isStableSafe ↔ s+1<2^n := by
  constructor
  · intro h
    by_cases hn : s+1<2^n
    · exact hn
    · have he : s=2^n-1 := by omega
      rw [he,controlFinish_c0_all_ones] at h
      exact False.elim h
  · exact controlFinish_c0_aBits_safe s n

theorem controlFinish_e_carry_overflow (s n : Nat)
    (hs : s/2+1=2^n) :
    ¬ (controlFinish (.stable .e) (aExceptionBits s (n+1))).isStableSafe := by
  have he : s/2=2^n-1 := by omega
  simp only [aExceptionBits,he]
  split <;> rw [controlFinish_step]
  · change ¬ (controlFinish (unitDormant 0 true) (aExceptionBits (2^n-1) n)).isStableSafe
    rw [controlFinish_unit_all_ones]
    simp [unitDormant,ControlView.isStableSafe]
  · change ¬ (controlFinish (unitDormant 0 false) (aExceptionBits (2^n-1) n)).isStableSafe
    rw [controlFinish_unit_all_ones]
    simp [unitDormant,ControlView.isStableSafe]

/-- Exact stable-success characterization of the binary suffix at E
for values above the exceptional fixed point 2. A missing carry or
terminal all-ones C0 word is genuinely unsafe; there is no need to
impose a quarter-range estimate. -/
theorem controlFinish_e_oddpart_iff (m k r : Nat)
    (ho : m%2=1) (hs : 2+2^k*m<2^(k+r)) :
    (controlFinish (.stable .e) (aExceptionBits (2+2^k*m) (k+r))).isStableSafe ↔
      m+5<2^r := by
  constructor
  · induction k with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] at hs ⊢
      cases r with
      | zero => simp at hs
      | succ r =>
        intro h
        have hp : ¬ (2+m)%2=0 := by omega
        have hb : (2+m)/2+1≤2^r := by rw [Nat.pow_succ] at hs; omega
        by_cases hf : (2+m)/2+1<2^r
        · rw [controlFinish_e_carry _ _ hf,if_neg hp] at h
          have hc := (controlFinish_c0_bits_iff _ _ hf).1 h
          rw [Nat.pow_succ]
          omega
        · exact False.elim (controlFinish_e_carry_overflow _ _ (by omega) h)
    | succ k ih =>
      have hp : (2+2^(k+1)*m)%2=0 := by
        rw [Nat.pow_succ,Nat.mul_right_comm]
        omega
      have hd : (2+2^(k+1)*m)/2+1=2+2^k*m := by
        rw [Nat.pow_succ,Nat.mul_right_comm]
        omega
      rw [show k+1+r=(k+r)+1 by omega] at hs ⊢
      have hb : (2+2^(k+1)*m)/2+1≤2^(k+r) := by rw [hd]; rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm] at hs; omega
      intro h
      by_cases hf : (2+2^(k+1)*m)/2+1<2^(k+r)
      · rw [controlFinish_e_carry _ _ hf,if_pos hp,hd] at h
        exact ih (by omega) h
      · exact False.elim (controlFinish_e_carry_overflow _ _ (by omega) h)
  · exact controlFinish_e_oddpart_safe m k r ho

#print axioms controlFinish_e_oddpart_iff

#print axioms controlFinish_e_oddpart_safe
#print axioms controlFinish_e_odd_safe
end H013Separator
