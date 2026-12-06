import H013ControlAppend

namespace H013Separator

def ExtendedToken.width : ExtendedToken → Nat
  | .counter n | .sealed n => n
  | _ => 0

def tokenWidth : List ExtendedToken → Nat
  | [] => 0
  | t::ts => t.width+tokenWidth ts

theorem tokenWidth_append (ts us : List ExtendedToken) :
    tokenWidth (ts++us)=tokenWidth ts+tokenWidth us := by
  induction ts with
  | nil => simp [tokenWidth]
  | cons t ts ih => simp [tokenWidth,ih,Nat.add_assoc]

theorem tokenWidth_reverse (ts : List ExtendedToken) :
    tokenWidth ts.reverse=tokenWidth ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.reverse_cons,tokenWidth_append,tokenWidth,ih,Nat.add_comm]

def ControlView.localWidth : ControlView → Nat
  | .stable _ => 0
  | .dormant v _ => (v.width-2)+tokenWidth v.tokens

def ControlView.totalWidth (v : ControlView) (ts : List ExtendedToken) : Nat :=
  v.localWidth+tokenWidth ts

def ControlView.valid : ControlView → Prop
  | .stable _ => True
  | .dormant v _ => 0<v.size ∧ v.size≤2^(v.width-1+tokenWidth v.tokens)

private theorem local_fNext_length (v : NetView) (t : ExtendedToken) :
    (v.fNext t).tokens.length=v.tokens.length+1 := by
  cases t <;> simp [NetView.fNext,NetView.push,NetView.advance]

private theorem local_fNext_width (v : NetView) (t : ExtendedToken) :
    (v.fNext t).width=v.width ∧
      tokenWidth (v.fNext t).tokens=t.width+tokenWidth v.tokens := by
  cases t <;> simp [NetView.fNext,NetView.push,NetView.advance,tokenWidth,ExtendedToken.width]
  all_goals first | (by_cases h : (v.size-1)%2=0 <;> simp [h,ExtendedToken.width]) | (by_cases h : v.size%2=0 <;> simp [h,ExtendedToken.width])

private theorem local_fNext_size (v : NetView) (t : ExtendedToken)
    (h : 0<v.size) (hf : t=.first → 1<v.size) :
    0<(v.fNext t).size ∧ (v.fNext t).size≤2^t.width*v.size := by
  cases t with
  | counter n =>
    simp [NetView.fNext,NetView.push,ExtendedToken.width]
    exact Nat.mul_pos (Nat.two_pow_pos _) h
  | sealed n =>
    simp [NetView.fNext,NetView.push,ExtendedToken.width]
    exact Nat.mul_pos (Nat.two_pow_pos _) h
  | pass => simp [NetView.fNext,NetView.push,ExtendedToken.width,h]
  | first =>
    simp [NetView.fNext,NetView.push,NetView.advance,ExtendedToken.width]
    have := hf rfl
    omega
  | second =>
    simp [NetView.fNext,NetView.push,ExtendedToken.width]
    omega

theorem controlStep_length (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    let (u,us) := controlStep v t ts
    u.embed.workLength us≤v.embed.workLength (t::ts) := by
  cases v with
  | stable q =>
    cases q <;> cases t <;> simp [controlStep,ControlView.embed,ControlView.freshDormant,
      RecoveryView.workLength,RecoveryView.localLength]
  | dormant v odd =>
    by_cases h : t=.first ∧ v.size≤1
    · simp [controlStep,h,ControlView.embed,RecoveryView.workLength,RecoveryView.localLength]
    · simp [controlStep,h,ControlView.embed,RecoveryView.workLength,RecoveryView.localLength,local_fNext_length]
      omega

theorem controlStep_stable_length (q : RecoveryMode) (t : ExtendedToken)
    (ts : List ExtendedToken) :
    let (u,us) := controlStep (.stable q) t ts
    u.embed.workLength us=ts.length := by
  cases q <;> cases t <;> simp [controlStep,ControlView.embed,ControlView.freshDormant,
    RecoveryView.workLength,RecoveryView.localLength]

theorem controlStep_width (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    let (u,us) := controlStep v t ts
    u.totalWidth us≤v.totalWidth (t::ts) := by
  cases v with
  | stable q =>
    cases q <;> cases t <;> simp [controlStep,ControlView.totalWidth,ControlView.localWidth,
      ControlView.freshDormant,tokenWidth,ExtendedToken.width] <;> omega
  | dormant v odd =>
    by_cases h : t=.first ∧ v.size≤1
    · obtain ⟨rfl,_⟩ := h
      simp [controlStep,ControlView.totalWidth,ControlView.localWidth,tokenWidth_append,
        tokenWidth_reverse,tokenWidth,ExtendedToken.width, *]
    · simp [controlStep,h,ControlView.totalWidth,ControlView.localWidth,
        tokenWidth,local_fNext_width]
      omega

theorem controlStep_valid (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken)
    (h : v.valid) : (controlStep v t ts).1.valid := by
  cases v with
  | stable q =>
    cases q <;> cases t <;> simp [controlStep,ControlView.valid,ControlView.freshDormant,
      tokenWidth,Nat.two_pow_pos]
  | dormant v odd =>
    by_cases hg : t=.first ∧ v.size≤1
    · simp [controlStep,hg,ControlView.valid]
    · have hfit : t=.first → 1<v.size := by
        intro he
        by_cases hn : 1<v.size
        · exact hn
        · exact False.elim (hg ⟨he,by omega⟩)
      simp only [controlStep,hg,if_false,ControlView.valid] at h ⊢
      obtain ⟨hw,ht⟩ := local_fNext_width v t
      obtain ⟨hp,hs⟩ := local_fNext_size v t h.1 hfit
      refine ⟨hp,?_⟩
      rw [hw,ht,show v.width-1+(t.width+tokenWidth v.tokens)=t.width+(v.width-1+tokenWidth v.tokens) by omega,Nat.pow_add]
      exact Nat.le_trans hs (Nat.mul_le_mul_left _ h.2)

/-- Finite prefix normalization cannot increase the total number of
tokens (including the local buffer), or the total positive radix width. -/
theorem controlFinish_measures (v : ControlView) (ts : List ExtendedToken)
    (hv : v.valid) :
    let u := controlFinish v ts
    u.embed.localLength≤v.embed.workLength ts ∧
    u.localWidth≤v.totalWidth ts ∧ u.valid := by
  cases ts with
  | nil => simp [controlFinish_nil,RecoveryView.workLength,ControlView.totalWidth,tokenWidth,hv]
  | cons t ts =>
    rw [controlFinish_step]
    let p := controlStep v t ts
    have H := controlFinish_measures p.1 p.2 (controlStep_valid v t ts hv)
    exact ⟨Nat.le_trans H.1 (controlStep_length v t ts),
      Nat.le_trans H.2.1 (controlStep_width v t ts),H.2.2⟩
termination_by v.embed.workFuel ts
decreasing_by
  subst_vars
  exact controlStep_fuel v t ts

theorem controlFinish_stable_dormant_bound (q : RecoveryMode) (ts : List ExtendedToken)
    (v : NetView) (odd : Bool) (h : controlFinish (.stable q) ts=.dormant v odd) :
    v.tokens.length<ts.length ∧ tokenWidth v.tokens≤tokenWidth ts ∧
      0<v.size ∧ v.size≤2^(tokenWidth ts+1) := by
  have H := controlFinish_measures (.stable q) ts trivial
  rw [h] at H
  simp only [ControlView.embed,RecoveryView.localLength,RecoveryView.workLength,
    ControlView.localWidth,ControlView.totalWidth,Nat.zero_add,ControlView.valid] at H
  refine ⟨?_,by omega,H.2.2.1,?_⟩
  · cases ts with
    | nil => rw [controlFinish_nil] at h; contradiction
    | cons t ts =>
      rw [controlFinish_step] at h
      have K := controlFinish_measures (controlStep (.stable q) t ts).1
        (controlStep (.stable q) t ts).2 (controlStep_valid _ _ _ trivial)
      rw [h] at K
      have L := controlStep_stable_length q t ts
      change (controlStep (.stable q) t ts).1.embed.workLength
        (controlStep (.stable q) t ts).2=ts.length at L
      rw [L] at K
      have K1 : v.tokens.length≤ts.length := K.1
      simp; omega
  · have hb : v.width-1+tokenWidth v.tokens≤tokenWidth ts+1 := by omega
    exact Nat.le_trans H.2.2.2 (Nat.pow_le_pow_right (by decide) hb)

#print axioms controlFinish_measures
#print axioms controlFinish_stable_dormant_bound
end H013Separator
