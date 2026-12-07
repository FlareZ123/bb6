import H013ShadowMacro

namespace H013Separator
open H013Dyadic

/-- Stable terminal control and exact cancellation of signed credit error. -/
def shadowOK (v : ExactControl) (ts : List ExtendedToken) (y : Int) : Prop :=
  let r := shadowFinish v ts y
  r.1.project.isStableSafe ∧ r.1.project.closeStair.maxInput r.2=0

theorem shadowOK_append (v : ExactControl) (ts us : List ExtendedToken) (y : Int) :
    shadowOK v (ts++us) y ↔
      shadowOK (shadowFinish v ts y).1 us (shadowFinish v ts y).2 := by
  simp only [shadowOK,shadowFinish_append]

theorem shadowOK_step (v : ExactControl) (t : ExtendedToken)
    (ts : List ExtendedToken) (y : Int) :
    shadowOK v (t::ts) y ↔
      shadowOK (exactStep v t ts).1 (exactStep v t ts).2
        ((needStairOne v t).maxInput y) := by
  simp only [shadowOK,shadowFinish_step]

theorem shadowOK_epoch (v : NetView) :
    shadowOK (.stable .c0) v.epochTokens 0 ↔
      (controlFinish (.stable .c0) v.epochTokens).isStableSafe ∧
        v.epochStair.maxInput 0=0 := by
  unfold shadowOK NetView.epochStair
  dsimp only
  rw [shadowFinish_project,shadowFinish_value,Stair.maxInput_comp]
  rfl

/-- Every length-n pure binary suffix at F is safe and cancels all
nonpositive signed errors of magnitude at most 2^(n+1)+1. -/
theorem shadowOK_f_bits (s n : Nat) (y : Int)
    (hy : -(2:Int)^(n+1)-1≤y) (hy0 : y≤0) :
    shadowOK (.stable .f) (aExceptionBits s n) y := by
  induction n generalizing s y with
  | zero =>
    simp [shadowOK,aExceptionBits,shadowFinish_nil,ExactControl.project,ControlView.isStableSafe,
      ControlView.closeStair,Stair.maxInput] at *
    omega
  | succ n ih =>
    simp only [aExceptionBits]
    by_cases h : s%2=0
    · simp only [if_pos h]
      rw [shadowOK_step]
      simp only [exactStep,needStairOne,if_pos rfl,pushStair,Stair.addOffset,Stair.maxInput]
      apply ih
      · rw [Int.pow_succ] at hy
        simp at *
        omega
      · omega
    · simp only [if_neg h]
      rw [shadowOK_step]
      simp only [exactStep,needStairOne,show ExtendedToken.second≠.first from by decide,
        if_false,pushStair,Stair.addOffset,Stair.maxInput]
      apply ih
      · rw [Int.pow_succ] at hy
        simp at *
        omega
      · omega

/-- C0 needs two spare high zero bits in the input and a quarter
of the full dyadic signed-deficit allowance. This is uniform in
both length and the low-order carry pattern. -/
theorem shadowOK_c0_bits (s n : Nat) (y : Int)
    (hs : s+1<2^(n+1)) (hy : -(2:Int)^(n+1)-1≤y) (hy0 : y≤0) :
    shadowOK (.stable .c0) (aExceptionBits s (n+3)) y := by
  induction n generalizing s y with
  | zero =>
    have H : s=0 := by omega
    subst s
    simp [shadowOK,aExceptionBits,shadowFinish_step,shadowFinish_nil,exactStep,needStairOne,
      pushStair,Stair.addOffset,Stair.maxInput,ExtendedToken.c0Mode,
      ExactControl.project,ControlView.isStableSafe,ControlView.closeStair] at *
    omega
  | succ n ih =>
    rw [show n+1+3=n+3+1 by omega]
    simp only [aExceptionBits]
    by_cases h : s%2=0
    · simp only [if_pos h]
      rw [shadowOK_step]
      simp only [exactStep,ExtendedToken.c0Mode,needStairOne,Stair.maxInput]
      rw [show (2:Int)^0*((y-2)/2^0+1)-1-0=y-2 by simp]
      change shadowOK (.stable .f2) (aExceptionBits (s/2) (n+3)) (y-2)
      rw [show n+3=n+2+1 by omega]
      simp only [aExceptionBits]
      by_cases h2 : (s/2)%2=0
      · simp only [if_pos h2]
        rw [shadowOK_step]
        simp only [exactStep,needStairOne,pushStair,Stair.maxInput]
        apply shadowOK_f_bits (s/2/2) (n+2)
        · rw [Int.pow_succ] at hy
          rw [Int.pow_succ,Int.pow_succ]
          have hp : (2:Int)≤2^(n+1) := by
            rw [Int.pow_succ]; have H : 0<(2:Int)^n := Int.pow_pos (by decide)
            omega
          simp at *
          omega
        · omega
      · simp only [if_neg h2]
        rw [shadowOK_step]
        simp only [exactStep,needStairOne,pushStair,Stair.maxInput]
        apply shadowOK_f_bits (s/2/2) (n+2)
        · rw [Int.pow_succ] at hy
          rw [Int.pow_succ,Int.pow_succ]
          have hp : (2:Int)≤2^(n+1) := by
            rw [Int.pow_succ]; have H : 0<(2:Int)^n := Int.pow_pos (by decide)
            omega
          simp at *
          omega
        · omega
    · simp only [if_neg h]
      rw [shadowOK_step]
      simp only [exactStep,ExtendedToken.c0Mode,needStairOne,pushStair,Stair.addOffset,Stair.maxInput]
      apply ih
      · rw [Nat.pow_succ] at hs
        omega
      · rw [Int.pow_succ] at hy
        simp at *
        omega
      · omega

/-- Exact E carry macro, now including the signed numerical error.
Odd binary value switches to C0 and roughly doubles the resulting
deficit relative to an even value; the even case contracts it. -/
theorem shadowFinish_e_carry (s n : Nat) (h : s/2+1<2^n) (y : Int) :
    shadowFinish (.stable .e) (aExceptionBits s (n+1)) y =
      shadowFinish (.stable (if s%2=0 then .e else .c0))
        (aExceptionBits (s/2+1) n)
        (if s%2=0 then (y-1)/2 else 2*((y-1)/2)) := by
  simp only [aExceptionBits]
  by_cases he : s%2=0
  · simp only [if_pos he]
    rw [shadowFinish_step]
    change shadowFinish (.dormant ⟨[],1,1⟩ .bare true)
      (aExceptionBits (s/2) n) (Stair.identity.maxInput y)=_
    rw [Stair.maxInput_identity,shadowFinish_dormant_add _ _ _ _ _ (by decide) (by simpa [Nat.add_comm] using h)]
    simp [dormantActivationStair,ActivationKind.token,ActivationKind.demand,pushStair,
      Stair.addOffset,Stair.maxInput,Nat.add_comm]
  · simp only [if_neg he]
    rw [shadowFinish_step]
    change shadowFinish (.dormant ⟨[],1,1⟩ .bare false)
      (aExceptionBits (s/2) n) (Stair.identity.maxInput y)=_
    rw [Stair.maxInput_identity,shadowFinish_dormant_add _ _ _ _ _ (by decide) (by simpa [Nat.add_comm] using h)]
    simp [dormantActivationStair,ActivationKind.token,ActivationKind.demand,pushStair,
      Stair.addOffset,Stair.maxInput,Nat.add_comm]
    congr 1 <;> omega

/-- A low-valued pure binary suffix at E, excluding the fixed value
2, simultaneously forces stable control and zero numerical error.
The deficit bound is 2^(n+1)+2 for length n+5. -/
theorem shadowOK_e_bits (s n : Nat) (y : Int)
    (hs : 2<s) (hb : s-2<2^(n+1))
    (hy : -(2:Int)^(n+1)-2≤y) (hy0 : y≤0) :
    shadowOK (.stable .e) (aExceptionBits s (n+5)) y := by
  induction n generalizing s y with
  | zero =>
    have H : s=3 := by omega
    subst s
    rw [shadowOK,show 0+5=4+1 by decide,shadowFinish_e_carry 3 4 (by decide)]
    simp [aExceptionBits,shadowFinish_step,shadowFinish_nil,exactStep,needStairOne,
      pushStair,Stair.addOffset,Stair.maxInput,ExtendedToken.c0Mode,
      ExactControl.project,ControlView.isStableSafe,ControlView.closeStair] at *
    omega
  | succ n ih =>
    rw [show n+1+5=n+5+1 by omega]
    have hcarry : s/2+1<2^(n+5) := by
      rw [Nat.pow_succ] at hb
      have hp : 2≤2^(n+1) := by
        exact Nat.pow_le_pow_right (n:=2) (i:=1) (j:=n+1) (by decide) (by omega)
      have H : 2^(n+5)=2^(n+1)*16 := by
        rw [show n+5=n+1+4 by omega,Nat.pow_add]
      rw [H]
      omega
    unfold shadowOK
    rw [shadowFinish_e_carry s (n+5) hcarry y]
    by_cases he : s%2=0
    · simp only [if_pos he]
      apply ih
      · omega
      · rw [Nat.pow_succ] at hb
        omega
      · rw [Int.pow_succ] at hy
        omega
      · omega
    · simp only [if_neg he]
      change shadowOK (.stable .c0) (aExceptionBits (s/2+1) (n+5)) (2*((y-1)/2))
      rw [show n+5=n+2+3 by omega]
      apply shadowOK_c0_bits
      · rw [Nat.pow_succ] at hb
        rw [Nat.pow_succ,Nat.pow_succ]
        have hp : 2≤2^(n+1) := by
          exact Nat.pow_le_pow_right (n:=2) (i:=1) (j:=n+1) (by decide) (by omega)
        omega
      · rw [Int.pow_succ] at hy
        rw [Int.pow_succ,Int.pow_succ]
        have hp : 2≤(2:Int)^(n+1) := by
          rw [Int.pow_succ]; have H : 0<(2:Int)^n := Int.pow_pos (by decide)
          omega
        omega
      · omega

#print axioms shadowOK_epoch
#print axioms shadowOK_f_bits
#print axioms shadowOK_c0_bits
#print axioms shadowFinish_e_carry
#print axioms shadowOK_e_bits
end H013Separator
