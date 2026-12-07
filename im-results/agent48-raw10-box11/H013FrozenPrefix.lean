import H013MarkerLedger

namespace H013Separator

/-- Arithmetic of a C0-fixed word: counters remain counters; second
phases remain second exactly when the entering deficit is odd. The
nominal exponent is retained separately from the actual capacity. -/
def frozenFinish (e d : Nat) : List ExtendedToken → Option (Nat × Nat)
  | [] => some (e,d)
  | .counter n::ts => frozenFinish (e+n) ((d+1)*2^n) ts
  | .second::ts =>
    if d%2=1 then frozenFinish (e-1) ((d+1)/2) ts else none
  | _ => none

private theorem counter_frozen_safe (e d n : Nat)
    (h : (d+1)*2^n<2^(e+n)) : d+1<2^e := by
  rw [Nat.pow_add] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem second_frozen_safe (e d : Nat) (hd : d%2=1)
    (h : (d+1)/2<2^(e-1)) : 0<e ∧ d+1<2^e := by
  cases e with
  | zero => simp at h; omega
  | succ e => simp [Nat.pow_succ] at *; omega

/-- A positive final symbolic capacity implies all intermediate
source guards, not merely the last guard. The emitted word is
identical to the input word in chronological order. -/
theorem frozenFinish_sound (ts : List ExtendedToken) (e d E D : Nat)
    (v : NetView)
    (h : frozenFinish e d ts=some (E,D)) (hp : D<2^E)
    (hv : v.size=2^e-d) :
    d<2^e ∧ finishRecovery (.stable .c0 v) ts=
      some (.stable .c0 ⟨ts.reverse++v.tokens,2^E-D,v.width⟩) := by
  induction ts generalizing e d v with
  | nil =>
    simp [frozenFinish] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨hp,?_⟩
    rw [finishRecovery_nil]
    cases v
    simp_all
  | cons t ts ih =>
    cases t with
    | first => simp [frozenFinish] at h
    | sealed n => simp [frozenFinish] at h
    | pass => simp [frozenFinish] at h
    | counter n =>
      simp only [frozenFinish] at h
      let u := v.c0Next (.counter n)
      have hs : u.size=2^(e+n)-(d+1)*2^n := by
        simp [u,NetView.c0Next,NetView.advance,NetView.push,hv,Nat.pow_add]
        rw [Nat.mul_comm (2^n),Nat.sub_sub,Nat.sub_mul]
      obtain ⟨hpos,H⟩ := ih (e+n) ((d+1)*2^n) u h hs
      have hsafe := counter_frozen_safe e d n hpos
      have hguard : 1<v.size := by omega
      have hstep : recoveryViewStep (.stable .c0 v) (.counter n::ts)=
          some (.stable .c0 u,ts) := by simp [recoveryViewStep,hguard,u,ExtendedToken.c0Mode]
      refine ⟨by omega,?_⟩
      rw [finishRecovery_step hstep,H]
      simp [u,NetView.c0Next,NetView.advance,NetView.push,List.reverse_cons,List.append_assoc]
    | second =>
      by_cases ho : d%2=1
      · simp only [frozenFinish,ho,ite_true] at h
        -- The symbolic recursion proves positivity before applying the
        -- exact second-phase update, so exponent zero cannot occur.
        let u := v.c0Next .second
        have hsymbol : (d+1)/2<2^(e-1) := by
          let z : NetView := ⟨[],2^(e-1)-(d+1)/2,1⟩
          exact (ih (e-1) ((d+1)/2) z h rfl).1
        obtain ⟨he,hpos⟩ := second_frozen_safe e d ho hsymbol
        have hguard : 1<v.size := by omega
        have heven : 2^e%2=0 := by
          cases e with
          | zero => omega
          | succ e => simp [Nat.pow_succ]
        have hvodd : (v.size-1)%2=0 := by omega
        have hs : u.size=2^(e-1)-(d+1)/2 := by
          simp [u,NetView.c0Next,NetView.advance,NetView.push,hvodd]
          cases e with
          | zero => omega
          | succ e => simp [Nat.pow_succ] at *; omega
        obtain ⟨_,H⟩ := ih (e-1) ((d+1)/2) u h hs
        have hstep : recoveryViewStep (.stable .c0 v) (.second::ts)=
            some (.stable .c0 u,ts) := by simp [recoveryViewStep,hguard,u,ExtendedToken.c0Mode]
        refine ⟨by omega,?_⟩
        rw [finishRecovery_step hstep,H]
        simp [u,NetView.c0Next,NetView.advance,NetView.push,hvodd,List.reverse_cons,List.append_assoc]
      · simp [frozenFinish,ho] at h

theorem frozenFinish_append (e d : Nat) (ts us : List ExtendedToken) :
    frozenFinish e d (ts++us)=(frozenFinish e d ts).bind
      (fun p=>frozenFinish p.1 p.2 us) := by
  induction ts generalizing e d with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [frozenFinish,ih]
    split <;> simp [ih]

/-- Fixed-prefix factoring for complete numeric recovery. -/
theorem finishRecovery_frozen_prefix (e d E D : Nat) (v : NetView)
    (ts us : List ExtendedToken)
    (hf : frozenFinish e d ts=some (E,D)) (hp : D<2^E)
    (hv : v.size=2^e-d) :
    finishRecovery (.stable .c0 v) (ts++us)=
      finishRecovery (.stable .c0 ⟨ts.reverse++v.tokens,2^E-D,v.width⟩) us := by
  rw [finishRecovery_append,(frozenFinish_sound ts e d E D v hf hp hv).2]
  rfl

#print axioms frozenFinish_sound
#print axioms finishRecovery_frozen_prefix
end H013Separator
