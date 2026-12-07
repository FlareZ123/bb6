import H013OddPart

namespace H013Separator

/-- k floor-halving steps, retaining the exact emitted low bits. -/
def NetView.halveBits (v : NetView) (k : Nat) : NetView :=
  ⟨(aExceptionBits v.size k).reverse++v.tokens,v.size/2^k,v.width⟩

theorem NetView.halveBits_zero (v : NetView) : v.halveBits 0=v := by
  cases v
  simp [NetView.halveBits,aExceptionBits]

theorem NetView.halveBits_succ (v : NetView) (k : Nat) (hv : 0<v.size) :
    (v.fNext .first).halveBits k=v.halveBits (k+1) := by
  rw [fNext_first_bits v hv]
  simp [NetView.halveBits,aExceptionBits,List.reverse_cons,List.append_assoc,
    Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem finishRecovery_c0_seconds (v : NetView) (k : Nat) (us : List ExtendedToken)
    (hfit : 2^k≤v.size) :
    finishRecovery (.stable .c0 v) (List.replicate k .second++us)=
      finishRecovery (.stable .c0 (v.halveBits k)) us := by
  induction k generalizing v with
  | zero => simp [NetView.halveBits_zero]
  | succ k ih =>
    have hv : 1<v.size := by
      have hp := Nat.two_pow_pos k
      rw [Nat.pow_succ] at hfit
      omega
    have H : recoveryViewStep (.stable .c0 v) (.second::(List.replicate k .second++us))=
        some (.stable .c0 (v.fNext .first),List.replicate k .second++us) := by
      simp [recoveryViewStep,hv,NetView.c0Next,NetView.fNext,NetView.push,ExtendedToken.c0Mode]
    rw [List.replicate_succ,List.cons_append,finishRecovery_step H]
    have hn : 2^k≤(v.fNext .first).size := by
      rw [fNext_first_bits v (by omega)]
      change 2^k≤v.size/2
      rw [Nat.pow_succ] at hfit
      omega
    rw [ih _ hn,NetView.halveBits_succ v k (by omega)]

/-- Whole run of even E carries in one exact arithmetic macro.
The same prefix is retained, including all emitted phase bits. -/
theorem finishRecovery_e_even_run (v : NetView) (m k r : Nat)
    (hm : m+5<2^r) (hfit : 2^k≤v.size) :
    finishRecovery (.stable .e v) (aExceptionBits (2+2^k*m) (k+r))=
      finishRecovery (.stable .e (v.halveBits k)) (aExceptionBits (2+m) r) := by
  induction k generalizing v with
  | zero => simp [NetView.halveBits_zero]
  | succ k ih =>
    have hv : 1<v.size := by
      have hp := Nat.two_pow_pos k
      rw [Nat.pow_succ] at hfit
      omega
    have hp : (2+2^(k+1)*m)%2=0 := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    have hd : (2+2^(k+1)*m)/2+1=2+2^k*m := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    have hh := Nat.mul_lt_mul_of_pos_left hm (Nat.two_pow_pos k)
    rw [Nat.mul_add,← Nat.pow_add] at hh
    have hf : (2+2^(k+1)*m)/2+1<2^(k+r) := by
      rw [hd]
      have hp := Nat.two_pow_pos k
      omega
    rw [show k+1+r=(k+r)+1 by omega,finishRecovery_e_bits _ _ _ hf,if_pos hv,if_pos hp,hd]
    have he : (v.advance 1).push .second=v.fNext .first := by
      simp [NetView.fNext,NetView.push]
    rw [he]
    have hn : 2^k≤(v.fNext .first).size := by
      rw [fNext_first_bits v (by omega)]
      change 2^k≤v.size/2
      rw [Nat.pow_succ] at hfit
      omega
    rw [ih _ hn,NetView.halveBits_succ v k (by omega)]

theorem aExceptionBits_ones_prefix (s k r : Nat) :
    aExceptionBits (2^k*s+(2^k-1)) (k+r)=
      List.replicate k .second++aExceptionBits s r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0<2^k := Nat.two_pow_pos _
    have hd : (2^(k+1)*s+(2^(k+1)-1))/2=2^k*s+(2^k-1) := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    have ho : ¬ (2^(k+1)*s+(2^(k+1)-1))%2=0 := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    rw [show k+1+r=(k+r)+1 by omega]
    simp only [aExceptionBits,ho,ite_false,hd,List.replicate_succ,List.cons_append]
    rw [ih]

/-- A C0 suffix with k trailing ones consumes exactly k floor
halvings and then one unscaled decrement to enter F2. -/
theorem finishRecovery_c0_ones_zero (v : NetView) (s k r : Nat)
    (hfit : 2^(k+1)≤v.size) :
    finishRecovery (.stable .c0 v)
      (aExceptionBits (2^k*(2*s)+(2^k-1)) (k+1+r))=
      finishRecovery (.stable .f2 ((v.halveBits k).advance 1)) (aExceptionBits s r) := by
  have hk : 2^k≤v.size := by
    rw [Nat.pow_succ] at hfit
    omega
  rw [show k+1+r=k+(r+1) by omega,aExceptionBits_ones_prefix,
    finishRecovery_c0_seconds v k _ hk]
  have hv : 1<(v.halveBits k).size := by
    change 2≤v.size/2^k
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    rwa [Nat.mul_comm,← Nat.pow_succ]
  have H : recoveryViewStep (.stable .c0 (v.halveBits k)) (.first::aExceptionBits s r)=
      some (.stable .f2 ((v.halveBits k).advance 1),aExceptionBits s r) := by
    simp [recoveryViewStep,hv,NetView.c0Next,ExtendedToken.c0Mode]
  have hp : (2*s)%2=0 := by omega
  have hd : (2*s)/2=s := by omega
  simp only [aExceptionBits,hp,ite_true,hd]
  rw [finishRecovery_step H]

/-- F2 consumes exactly one binary bit, emitting a zero-width frame
without changing capacity, then enters the absorbing F mode. -/
theorem finishRecovery_f2_bits (v : NetView) (s n : Nat) :
    finishRecovery (.stable .f2 v) (aExceptionBits s (n+1))=
      finishRecovery (.stable .f (v.push (if s%2=0 then .pass else .sealed 0)))
        (aExceptionBits (s/2) n) := by
  simp only [aExceptionBits]
  by_cases hp : s%2=0
  · simp only [hp,ite_true]
    exact finishRecovery_step (by rfl)
  · simp only [hp,ite_false]
    exact finishRecovery_step (by rfl)

#print axioms finishRecovery_c0_seconds
#print axioms finishRecovery_e_even_run
#print axioms finishRecovery_c0_ones_zero
#print axioms finishRecovery_f2_bits
end H013Separator
