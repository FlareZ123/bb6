import H013ControlProjection

namespace H013Separator

def ControlView.isStableSafe : ControlView → Prop
  | .stable .f | .stable .f2 => True
  | _ => False

def unitDormant (k : Nat) (odd : Bool) : ControlView :=
  .dormant ⟨List.replicate k .first,1,1⟩ odd

theorem controlFinish_f2_aBits (s n : Nat) :
    controlFinish (.stable .f2) (aExceptionBits s (n+1))=.stable .f := by
  simp only [aExceptionBits]
  split <;> rw [controlFinish_step] <;> exact controlFinish_f _

/-- A unit dormant register consumes low 1 bits, storing zero bits.
At the first zero it replays the stored zeros followed by a one:
ordinary binary increment, not a heuristic abstraction. -/
theorem controlFinish_unit_increment (s n k : Nat) (odd : Bool)
    (h : s+1<2^n) :
    controlFinish (unitDormant k odd) (aExceptionBits s n)=
      controlFinish (.stable (if odd then .e else .c0))
        (List.replicate k .first++aExceptionBits (s+1) n) := by
  induction n generalizing s k with
  | zero => simp at h
  | succ n ih =>
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · have hne : ¬ (s+1)%2=0 := by omega
      have hd : (s+1)/2=s/2 := by omega
      simp only [if_pos he,if_neg hne,hd]
      rw [controlFinish_step]
      simp [controlStep,unitDormant]
    · have he' : (s+1)%2=0 := by omega
      have hd : (s+1)/2=s/2+1 := by omega
      simp only [if_neg he,if_pos he',hd]
      rw [controlFinish_step]
      have hnext : s/2+1<2^n := by rw [Nat.pow_succ] at h; omega
      have heq : controlStep (unitDormant k odd) .second (aExceptionBits (s/2) n)
          =(unitDormant (k+1) odd,aExceptionBits (s/2) n) := by
        simp [controlStep,unitDormant,NetView.fNext,NetView.push,List.replicate_succ]
      rw [heq]
      rw [ih (s/2) (k+1) hnext]
      simp [List.replicate_succ',List.append_assoc]

/-- At E a first bit activates an odd dormant unit, and a second bit
an even one. In either case the remaining binary word is incremented.
If the carry fits, the word is one bit shorter. -/
theorem controlFinish_e_carry (s n : Nat) (h : s/2+1<2^n) :
    controlFinish (.stable .e) (aExceptionBits s (n+1))=
      controlFinish (.stable (if s%2=0 then .e else .c0))
        (aExceptionBits (s/2+1) n) := by
  simp only [aExceptionBits]
  split <;> rw [controlFinish_step]
  · change controlFinish (unitDormant 0 true) (aExceptionBits (s/2) n)=_
    simpa [List.replicate] using controlFinish_unit_increment (s/2) n 0 true h
  · change controlFinish (unitDormant 0 false) (aExceptionBits (s/2) n)=_
    simpa [List.replicate] using controlFinish_unit_increment (s/2) n 0 false h

/-- At C0 the only bad doubler-only word is all ones.
Otherwise the first zero enters F2 and the following digit enters F. -/
theorem controlFinish_c0_aBits_safe (s n : Nat) (h : s+1<2^n) :
    (controlFinish (.stable .c0) (aExceptionBits s n)).isStableSafe := by
  induction n generalizing s with
  | zero => simp at h
  | succ n ih =>
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · simp only [if_pos he]
      rw [controlFinish_step]
      change (controlFinish (.stable .f2) (aExceptionBits (s/2) n)).isStableSafe
      cases n with
      | zero => simp [aExceptionBits,controlFinish_nil,ControlView.isStableSafe]
      | succ n => simp [controlFinish_f2_aBits,ControlView.isStableSafe]
    · simp only [if_neg he]
      rw [controlFinish_step]
      change (controlFinish (.stable .c0) (aExceptionBits (s/2) n)).isStableSafe
      apply ih
      rw [Nat.pow_succ] at h
      omega

/-- A low-valued binary suffix with value above the fixed point 2
cannot finish at C0, E, or a dormant control when entered at E.
The invariant 4*(s-2)<2^n survives every odd dormant activation.
This covers arbitrarily long suffixes, not a finite simulation. -/
theorem controlFinish_e_aBits_safe (s n : Nat) (hs : 2<s)
    (h : 4*(s-2)<2^n) :
    (controlFinish (.stable .e) (aExceptionBits s n)).isStableSafe := by
  induction n generalizing s with
  | zero => simp at h; omega
  | succ n ih =>
    have hp : 4≤2^n := by
      rw [Nat.pow_succ] at h
      by_cases hn : n<2
      · have hn' : n=0 ∨ n=1 := by omega
        rcases hn' with rfl|rfl <;> simp at h <;> omega
      · exact Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
    rw [controlFinish_e_carry s n (by rw [Nat.pow_succ] at h; omega)]
    by_cases he : s%2=0
    · simp only [if_pos he]
      apply ih
      · omega
      · rw [Nat.pow_succ] at h
        omega
    · simp only [if_neg he]
      apply controlFinish_c0_aBits_safe
      rw [Nat.pow_succ] at h
      omega

/-- The excluded fixed point is real. At any length at least two,
value 2 returns exactly the same unit odd dormant control. -/
theorem controlFinish_e_fixed_two (n : Nat) :
    controlFinish (.stable .e) (aExceptionBits 2 (n+2))=unitDormant 1 true := by
  induction n with
  | zero =>
    simp only [aExceptionBits]
    change controlFinish (.stable .e) [.first,.second]=_
    rw [controlFinish_step]
    change controlFinish (unitDormant 0 true) [.second]=_
    rw [controlFinish_step]
    change controlFinish (unitDormant 1 true) []=_
    exact controlFinish_nil _
  | succ n ih =>
    have hp : 2<2^(n+2) := by
      have H : 4≤2^(n+2) := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
      omega
    rw [show n+1+2=(n+2)+1 by omega,controlFinish_e_carry 2 (n+2) (by simpa using hp)]
    exact ih

#print axioms controlFinish_unit_increment
#print axioms controlFinish_e_aBits_safe
#print axioms controlFinish_e_fixed_two
end H013Separator
