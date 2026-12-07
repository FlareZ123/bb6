import H013FrozenPrefix
import H013BinaryMacro

namespace H013Separator
open H013Dyadic

/-- All C0 second phases act on the signed shadow by the same
shifted dyadic division, independently of numerical guards. -/
theorem shadowFinish_c0_seconds (k : Nat) (ts : List ExtendedToken) (y : Int) :
    shadowFinish (.stable .c0) (List.replicate k .second++ts) y=
      shadowFinish (.stable .c0) ts ((y+1)/2^k-1) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,shadowFinish_step]
    simp only [exactStep,ExtendedToken.c0Mode,needStairOne,pushStair,Stair.addOffset,Stair.maxInput]
    rw [ih]
    congr 1
    have he : (y-1)/2+1=(y+1)/2 := by omega
    simp only [Int.pow_zero,Int.one_mul] <;> try simp only [Int.reduceNeg,Int.reduceAdd,Int.sub_zero]
    rw [show (2:Int)^(k+1)=2*2^k by rw [Int.pow_succ,Int.mul_comm],← Int.ediv_ediv_of_nonneg (by decide : (0:Int)≤2)]
    congr 2 <;> omega

theorem shadowFinish_c0_ones_zero (k s r : Nat) (y : Int) :
    shadowFinish (.stable .c0)
      (aExceptionBits (2^k*(2*s)+(2^k-1)) (k+1+r)) y=
      shadowFinish (.stable .f2) (aExceptionBits s r) ((y+1)/2^k-3) := by
  rw [show k+1+r=k+(r+1) by omega,aExceptionBits_ones_prefix,
    shadowFinish_c0_seconds]
  have hp : (2*s)%2=0 := by omega
  have hd : (2*s)/2=s := by omega
  simp only [aExceptionBits,hp,ite_true,hd,shadowFinish_step,exactStep,
    ExtendedToken.c0Mode,needStairOne,Stair.maxInput]
  congr 1
  simp
  omega

theorem shadowFinish_f2_bits (s n : Nat) (y : Int) :
    shadowFinish (.stable .f2) (aExceptionBits s (n+1)) y=
      shadowFinish (.stable .f) (aExceptionBits (s/2) n)
        (2*((y+1)/2)-if s%2=0 then 1 else 0) := by
  simp only [aExceptionBits]
  by_cases hp : s%2=0
  · simp [hp,shadowFinish_step,exactStep,needStairOne,pushStair,Stair.maxInput]
    congr 1
    omega
  · simp [hp,shadowFinish_step,exactStep,needStairOne,pushStair,Stair.maxInput]
    congr 1
    omega

/-- Sharp C0 binary-tail saturation criterion for any number k of
leading second phases, followed by a first phase and at least one
further binary phase. Here l is the number of phases after F2.
The only inequality is an exact bound on the incoming signed
shadow, rather than a worst-case dyadic reserve. -/
theorem shadowOK_c0_ones_zero_iff (k s l : Nat) (y : Int)
    (hs : s<2^(l+1)) (hy : y≤0) :
    shadowOK (.stable .c0)
      (aExceptionBits (2^k*(2*s)+(2^k-1)) (k+1+(l+1))) y ↔
      (2:Int)^(k+1)*(1-2^l-(s/2:Nat))-1≤y := by
  have hdiv : ((y+1)/2^k-3+1)/2=(y+1)/2^(k+1)-1 := by
    rw [Int.pow_succ,← Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide : (0:Int)<2)))]
    omega
  have hp : (0:Int)<2^(k+1) := Int.pow_pos (by decide)
  have hq : (0:Int)<2^k := Int.pow_pos (by decide)
  have hneg : (y+1)/2^(k+1)≤0 := by
    rw [Int.ediv_le_iff_le_mul hp]
    have H : 2≤(2:Int)^(k+1) := by
      rw [Int.pow_succ]
      omega
    omega
  have hf : s/2<2^l := by rw [Nat.pow_succ] at hs; omega
  have hb : (s/2:Int)<(2:Int)^l := by exact_mod_cast hf
  unfold shadowOK
  rw [shadowFinish_c0_ones_zero,shadowFinish_f2_bits,hdiv]
  change shadowOK (.stable .f) (aExceptionBits (s/2) l)
    (2*((y+1)/2^(k+1)-1)-if s%2=0 then 1 else 0) ↔ _
  rw [shadowOK_f_bits_iff _ _ hf]
  rw [Int.pow_succ]
  by_cases he : s%2=0 <;> simp only [he,ite_true,ite_false] <;>
    constructor
  all_goals
    intro H
    first
    | obtain ⟨hl,hu⟩ := H
      have hh : 1-2^l-(s/2:Nat)≤(y+1)/2^(k+1) := by omega
      rw [Int.le_ediv_iff_mul_le hp] at hh
      rw [Int.mul_comm] at hh
      omega
    | have hh : 1-2^l-(s/2:Nat)≤(y+1)/2^(k+1) := by
        rw [Int.le_ediv_iff_mul_le hp,Int.mul_comm]
        omega
      omega

/-- An entire initial E even-carry run is the same shifted dyadic
division as the C0 second run, with exact carry correction. -/
theorem shadowFinish_e_even_run (m k r : Nat) (y : Int)
    (hm : m+5<2^r) :
    shadowFinish (.stable .e) (aExceptionBits (2+2^k*m) (k+r)) y=
      shadowFinish (.stable .e) (aExceptionBits (2+m) r) ((y+1)/2^k-1) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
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
    rw [show k+1+r=(k+r)+1 by omega,shadowFinish_e_carry _ _ hf]
    simp only [hp,ite_true,hd]
    rw [ih]
    congr 1
    have he : (y-1)/2+1=(y+1)/2 := by omega
    rw [show (2:Int)^(k+1)=2*2^k by rw [Int.pow_succ,Int.mul_comm],← Int.ediv_ediv_of_nonneg (by decide : (0:Int)≤2)]
    congr 2 <;> omega

/-- For odd m, E strips every initial even carry and then enters C0
with the exact remaining phase and shadow. -/
theorem shadowFinish_e_oddpart (m k r : Nat) (y : Int)
    (hm : m+5<2^(r+1)) (ho : m%2=1) :
    shadowFinish (.stable .e) (aExceptionBits (2+2^k*m) (k+(r+1))) y=
      shadowFinish (.stable .c0) (aExceptionBits ((m+3)/2) r)
        (2*((y+1)/2^(k+1)-1)) := by
  rw [shadowFinish_e_even_run _ _ _ _ hm]
  have hf : (2+m)/2+1<2^r := by rw [Nat.pow_succ] at hm; omega
  rw [shadowFinish_e_carry _ _ hf]
  have he : ¬ (2+m)%2=0 := by omega
  simp only [he,ite_false]
  rw [show (2+m)/2+1=(m+3)/2 by omega]
  congr 1
  rw [Int.pow_succ,← Int.ediv_ediv_of_nonneg
      (Int.le_of_lt (Int.pow_pos (by decide : (0:Int)<2)))]
  omega

#print axioms shadowOK_c0_ones_zero_iff
#print axioms shadowFinish_e_oddpart

theorem shadowOK_c0_last_zero_false (k : Nat) (y : Int) (hy : y≤0) :
    ¬ shadowOK (.stable .c0)
      (aExceptionBits (2^k-1) (k+1)) y := by
  have H := shadowFinish_c0_ones_zero k 0 0 y
  simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at H
  unfold shadowOK
  rw [H]
  simp [aExceptionBits,shadowFinish_nil,ExactControl.project,ControlView.isStableSafe,
    ControlView.closeStair,Stair.maxInput]
  have hp : 0<(2:Int)^k := Int.pow_pos (by decide)
  have he : (y+1)/2^k≤1 := by rw [Int.ediv_le_iff_le_mul hp]; omega
  omega

/-- Every fitting word that is not all ones has a unique first zero
and a quotient; existence is enough for the arithmetic interface. -/
theorem binary_first_zero_decompose (s n : Nat) (hs : s+1<2^n) :
    ∃ k b r : Nat, n=k+1+r ∧ b<2^r ∧ s=2^k*(2*b)+(2^k-1) := by
  induction n generalizing s with
  | zero => simp at hs
  | succ n ih =>
    rw [Nat.pow_succ] at hs
    by_cases he : s%2=0
    · refine ⟨0,s/2,n,by omega,by omega,?_⟩
      simp
      omega
    · have hq : s/2+1<2^n := by omega
      obtain ⟨k,b,r,hn,hb,hs'⟩ := ih (s/2) hq
      refine ⟨k+1,b,r,by omega,hb,?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm]
      have hp := Nat.two_pow_pos k
      omega

/-- Exact C0 saturation test for every fitting binary suffix and
every nonpositive incoming signed credit. It excludes both a missing
first phase and a first phase in the last position. -/
theorem shadowOK_c0_bits_iff (s n : Nat) (y : Int)
    (hs : s<2^n) (hy : y≤0) :
    shadowOK (.stable .c0) (aExceptionBits s n) y ↔
      ∃ k b l : Nat, n=k+1+(l+1) ∧ b<2^(l+1) ∧
        s=2^k*(2*b)+(2^k-1) ∧
        (2:Int)^(k+1)*(1-2^l-(b/2:Nat))-1≤y := by
  constructor
  · intro h
    have hc : (controlFinish (.stable .c0) (aExceptionBits s n)).isStableSafe := by
      have H := h.1
      rwa [shadowFinish_project] at H
    have hfit := (controlFinish_c0_bits_iff _ _ hs).1 hc
    obtain ⟨k,b,r,hn,hb,hb'⟩ := binary_first_zero_decompose s n hfit
    cases r with
    | zero =>
      have hz : b=0 := by simp at hb; omega
      subst b
      have he : s=2^k-1 := by simpa using hb'
      rw [he,show n=k+1 by omega] at h
      exact False.elim (shadowOK_c0_last_zero_false k y hy h)
    | succ l =>
      refine ⟨k,b,l,by omega,hb,hb',?_⟩
      rw [hn,hb'] at h
      exact (shadowOK_c0_ones_zero_iff k b l y hb hy).1 h
  · rintro ⟨k,b,l,hn,hb,hb',hbound⟩
    rw [hn,hb']
    exact (shadowOK_c0_ones_zero_iff k b l y hb hy).2 hbound

/-- Exact reduction of E saturation to the sharp C0 test. Unlike
the earlier uniform estimate, no safety margin beyond the actual
terminal-control criterion is needed. -/
theorem shadowOK_e_oddpart_iff (m k r : Nat) (y : Int)
    (ho : m%2=1) (hs : 2+2^k*m<2^(k+r)) :
    shadowOK (.stable .e) (aExceptionBits (2+2^k*m) (k+r)) y ↔
      ∃ r0, r=r0+1 ∧ m+5<2^(r0+1) ∧
        shadowOK (.stable .c0) (aExceptionBits ((m+3)/2) r0)
          (2*((y+1)/2^(k+1)-1)) := by
  constructor
  · intro h
    have hc : (controlFinish (.stable .e) (aExceptionBits (2+2^k*m) (k+r))).isStableSafe := by
      have H := h.1
      rwa [shadowFinish_project] at H
    have hfit := (controlFinish_e_oddpart_iff m k r ho hs).1 hc
    cases r with
    | zero => simp at hfit
    | succ r =>
      refine ⟨r,rfl,hfit,?_⟩
      unfold shadowOK at h ⊢
      rw [shadowFinish_e_oddpart m k r y hfit ho] at h
      exact h
  · rintro ⟨r0,rfl,hfit,h⟩
    unfold shadowOK at h ⊢
    rw [shadowFinish_e_oddpart m k r0 y hfit ho]
    exact h

#print axioms shadowOK_c0_bits_iff
#print axioms shadowOK_e_oddpart_iff

end H013Separator
