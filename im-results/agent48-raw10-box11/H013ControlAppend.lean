import H013ControlBinary

namespace H013Separator

theorem controlStep_append (v : ControlView) (t : ExtendedToken)
    (ts us : List ExtendedToken) :
    controlStep v t (ts++us)=((controlStep v t ts).1,(controlStep v t ts).2++us) := by
  cases v with
  | stable q => cases q <;> cases t <;> rfl
  | dormant v o =>
    by_cases h : t=.first ∧ v.size≤1 <;> simp [controlStep,h,List.append_assoc]

/-- Processing a prefix in isolation is exact: any dormant buffer is
retained and any reinserted tokens stay before the untouched suffix. -/
theorem controlFinish_append (v : ControlView) (ts us : List ExtendedToken) :
    controlFinish v (ts++us)=controlFinish (controlFinish v ts) us := by
  cases ts with
  | nil => simp [controlFinish_nil]
  | cons t ts =>
    rw [List.cons_append,controlFinish_step,controlStep_append]
    simp only
    rw [controlFinish_step v t ts]
    exact controlFinish_append (controlStep v t ts).1 (controlStep v t ts).2 us
termination_by v.embed.workFuel ts
decreasing_by
  subst_vars
  exact controlStep_fuel v t ts

private theorem local_first (v : NetView) (h : 1<v.size) :
    v.fNext .first=
      ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
        v.size/2,v.width⟩ := by
  simp only [NetView.fNext,if_pos rfl,NetView.advance,NetView.push]
  by_cases he : v.size%2=0
  · have ho : ¬ (v.size-1)%2=0 := by omega
    simp [he,ho]
    omega
  · have ho : (v.size-1)%2=0 := by omega
    simp [he,ho]
    omega

private theorem local_second (v : NetView) :
    v.fNext .second=
      ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩ := by
  simp only [NetView.fNext,show ExtendedToken.second≠.first from by decide,
    if_false,NetView.push]
  by_cases he : v.size%2=0
  · have ho : ¬ (v.size+1)%2=0 := by omega
    simp [he,ho]
  · have ho : (v.size+1)%2=0 := by omega
    simp [he,ho]

/-- Any dormant register of positive local size adds that exact size
to a binary suffix, provided the carry fits. The entire previous local
signature is replayed, and the transformed suffix is otherwise intact.
This is valid even for mixed counter/doubler local buffers. -/
theorem controlFinish_dormant_add (v : NetView) (odd : Bool) (s n : Nat)
    (hv : 0<v.size) (h : v.size+s<2^n) :
    controlFinish (.dormant v odd) (aExceptionBits s n)=
      controlFinish (.stable (if odd then .e else .c0))
        (v.tokens.reverse++aExceptionBits (v.size+s) n) := by
  induction n generalizing v s with
  | zero => simp at h; omega
  | succ n ih =>
    have hp : v.size+s<2^n*2 := by simpa [Nat.pow_succ] using h
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · simp only [if_pos he]
      rw [controlFinish_step]
      by_cases hg : v.size≤1
      · have hv' : v.size=1 := by omega
        have hpar : ¬ (v.size+s)%2=0 := by omega
        have hd : (v.size+s)/2=s/2 := by omega
        simp [controlStep,hg,hpar,hd]
      · have hfit : 1<v.size := by omega
        simp only [controlStep,true_and,hg,if_false,local_first v hfit]
        have hpos : 0<v.size/2 := by omega
        have hbound : v.size/2+s/2<2^n := by omega
        let u : NetView := ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
          v.size/2,v.width⟩
        change controlFinish (.dormant u odd) (aExceptionBits (s/2) n)=_
        rw [ih u (s/2) hpos hbound]
        have hpar : (v.size+s)%2=v.size%2 := by omega
        have hd : (v.size+s)/2=v.size/2+s/2 := by omega
        simp [u,hpar,hd,List.reverse_cons,List.append_assoc]
    · simp only [if_neg he]
      rw [controlFinish_step]
      simp only [controlStep,show ¬ (ExtendedToken.second=ExtendedToken.first ∧ v.size≤1) from by simp,if_false,local_second]
      have hpos : 0<(v.size+1)/2 := by omega
      have hbound : (v.size+1)/2+s/2<2^n := by omega
      let u : NetView := ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩
      change controlFinish (.dormant u odd) (aExceptionBits (s/2) n)=_
      rw [ih u (s/2) hpos hbound]
      have hpar : (v.size+s)%2=(v.size+1)%2 := by omega
      have hd : (v.size+s)/2=(v.size+1)/2+s/2 := by omega
      simp [u,hpar,hd,List.reverse_cons,List.append_assoc]

#print axioms controlFinish_append
#print axioms controlFinish_dormant_add
end H013Separator
