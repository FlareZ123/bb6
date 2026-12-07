import H013ControlProjection

namespace H013Separator

/-- The stable register, or the latent tail when a dormant register is live.
The local dormant size is already retained in the guard-free control view. -/
def RecoveryView.mainCapacity : RecoveryView → Nat
  | .stable _ v => v.size
  | .dormant v => v.tailNet.size

/-- Ceiling division by a positive dyadic radix. -/
def ceilPow (n b : Nat) : Nat := (b+2^n-1)/2^n

theorem ceilPow_le_iff {n b c : Nat} :
    ceilPow n b≤c ↔ b≤2^n*c := by
  unfold ceilPow
  rw [Nat.div_le_iff_le_mul (Nat.two_pow_pos _),Nat.mul_comm c]
  have hp := Nat.two_pow_pos n
  omega

theorem ceilPow_pos (n : Nat) {b : Nat} (h : 0<b) : 0<ceilPow n b := by
  by_cases hz : 0<ceilPow n b
  · exact hz
  · have H := (ceilPow_le_iff (n:=n) (b:=b) (c:=0)).1 (by omega)
    simp at H
    omega

private theorem scale_sub_need {n b s : Nat} (h : 1+ceilPow n b≤s) :
    b≤2^n*(s-1) := by
  apply ceilPow_le_iff.1
  omega

private theorem scale_mono {a c x y : Nat} (ha : a≤c) (hx : x≤y) :
    2^a*x≤2^c*y :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) hx

/-- A sharp head-independent lower bound: padding can undo a
doubler with odd interior, which loses exactly one low unit. -/
theorem netView_pad_lower (v : NetView) (n : Nat) :
    2^n*(2*v.size-1)≤(v.pad n).size := by
  cases v with
  | mk ts s w =>
    have H : 2^n*(2*s-1)≤2^n*(2*s) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    cases ts with
    | nil => simpa [NetView.pad,Nat.pow_succ,Nat.mul_assoc] using H
    | cons t ts =>
      cases t <;> simp [NetView.pad,Nat.pow_succ,Nat.mul_assoc] <;> exact H

/-- Exact inverse requirements for the F update, and sufficient
head-independent inverse requirements for C0. The output target b
is strictly positive. -/
def fNeed (t : ExtendedToken) (b : Nat) : Nat :=
  match t with
  | .first => 2*b
  | .second => 2*b-1
  | .counter n | .sealed n => ceilPow n b
  | .pass => b

def padNeed (n b : Nat) : Nat := 1+(ceilPow n b+2)/2

def c0Need (t : ExtendedToken) (b : Nat) : Nat :=
  match t with
  | .first => b+1
  | .second => 2*b
  | .counter n => 1+ceilPow n b
  | .sealed n => padNeed (n+1) b
  | .pass => padNeed 0 b

private theorem padNeed_ge_two {n b : Nat} (hb : 0<b) : 2≤padNeed n b := by
  have H := ceilPow_pos n hb
  unfold padNeed
  omega

private theorem padNeed_sound {v : NetView} {n b : Nat}
    (h : padNeed n b≤v.size) : b≤((v.advance 1).pad n).size := by
  apply Nat.le_trans _ (netView_pad_lower (v.advance 1) n)
  apply ceilPow_le_iff.1
  unfold padNeed at h
  simp [NetView.advance]
  omega

theorem fNeed_sound {v : NetView} {t : ExtendedToken} {b : Nat}
    (hb : 0<b) (h : fNeed t b≤v.size) :
    ¬ (t=.first ∧ v.size≤1) ∧ b≤(v.fNext t).size := by
  cases t with
  | first =>
    simp [fNeed] at h
    simp [NetView.fNext,NetView.push,NetView.advance]
    omega
  | second =>
    simp [fNeed] at h
    simp [NetView.fNext,NetView.push]
    omega
  | counter n =>
    simp [fNeed] at h
    simpa [NetView.fNext,NetView.push] using (ceilPow_le_iff.1 h)
  | sealed n =>
    simp [fNeed] at h
    simpa [NetView.fNext,NetView.push] using (ceilPow_le_iff.1 h)
  | pass => simpa [fNeed,NetView.fNext,NetView.push] using h

theorem c0Need_sound {v : NetView} {t : ExtendedToken} {b : Nat}
    (hb : 0<b) (h : c0Need t b≤v.size) :
    1<v.size ∧ b≤(v.c0Next t).size := by
  cases t with
  | first =>
    simp [c0Need] at h
    simp [NetView.c0Next,NetView.advance]
    omega
  | second =>
    simp [c0Need] at h
    simp [NetView.c0Next,NetView.advance,NetView.push]
    omega
  | counter n =>
    simp [c0Need] at h
    have H := ceilPow_pos n hb
    exact ⟨by omega,by simpa [NetView.c0Next,NetView.advance,NetView.push] using scale_sub_need h⟩
  | sealed n =>
    exact ⟨Nat.lt_of_lt_of_le (by decide : 1<2)
      (Nat.le_trans (padNeed_ge_two (n:=n+1) hb) h),padNeed_sound h⟩
  | pass =>
    exact ⟨Nat.lt_of_lt_of_le (by decide : 1<2)
      (Nat.le_trans (padNeed_ge_two (n:=0) hb) h),padNeed_sound h⟩

/-- Activation cost independent of the delimiter, retaining the exact
local register width and parity. Bare odd width <=1 is the only
possibility that halves the latent capacity. -/
def activationNeed (w : Nat) (odd : Bool) (b : Nat) : Nat :=
  if odd then
    if w≤1 then 2*b else 1+ceilPow (w-2) b
  else 1+ceilPow (w-1) b

theorem activationNeed_sound {v : DormantView} {b : Nat}
    (hb : 0<b) (h : activationNeed v.localNet.width v.odd b≤v.tailNet.size) :
    v.d.demand<v.tailNet.size ∧ b≤v.activate.size := by
  have hd : v.d.demand≤1 := by cases v.d <;> decide
  cases ho : v.odd with
  | false =>
    simp [activationNeed,ho] at h
    have H := ceilPow_pos (v.localNet.width-1) hb
    have hs : 1<v.tailNet.size := by omega
    refine ⟨by omega,?_⟩
    have hb' := scale_sub_need h
    have hx : v.tailNet.size-1≤v.tailNet.size-v.d.demand := by omega
    cases hk : v.d with
    | bare =>
      simpa [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push] using hb'
    | one =>
      simpa [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push] using
        Nat.le_trans hb' (scale_mono (c:=v.localNet.width) (y:=v.tailNet.size-1) (by omega) (Nat.le_refl _))
    | two =>
      simpa [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push] using
        Nat.le_trans hb' (scale_mono (c:=v.localNet.width) (y:=v.tailNet.size) (by omega) (by omega))
  | true =>
    by_cases hw : v.localNet.width≤1
    · simp [activationNeed,ho,hw] at h
      refine ⟨by omega,?_⟩
      cases hk : v.d with
      | bare =>
        simp [DormantView.activate,ActivationKind.token,ho,hw,hk,ActivationKind.demand,NetView.advance,NetView.push]
        omega
      | one =>
        simp [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push,
          show v.localNet.width-1=0 by omega]
        omega
      | two =>
        simp [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push,
          show v.localNet.width-1=0 by omega]
        omega
    · simp [activationNeed,ho,hw] at h
      have H := ceilPow_pos (v.localNet.width-2) hb
      refine ⟨by omega,?_⟩
      have hb' := scale_sub_need h
      cases hk : v.d with
      | bare =>
        simpa [DormantView.activate,ActivationKind.token,ho,hw,hk,ActivationKind.demand,NetView.advance,NetView.push] using hb'
      | one =>
        simpa [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push] using
          Nat.le_trans hb' (scale_mono (c:=v.localNet.width-1) (y:=v.tailNet.size-1) (by omega) (Nat.le_refl _))
      | two =>
        simpa [DormantView.activate,ActivationKind.token,ho,hk,ActivationKind.demand,NetView.advance,NetView.push] using
          Nat.le_trans hb' (scale_mono (c:=v.localNet.width-1) (y:=v.tailNet.size) (by omega) (by omega))

/-- Required incoming capacity given the next control state's required
capacity. The control route does not depend on the stable register. -/
def controlNeedOne (v : ControlView) (t : ExtendedToken) (b : Nat) : Nat :=
  match v with
  | .stable .c0 => c0Need t b
  | .stable .f => fNeed t b
  | .stable .e => b
  | .stable .f2 =>
    match t with
    | .counter n => ceilPow (n+1) b
    | _ => b
  | .dormant net odd =>
    if t=.first ∧ net.size≤1 then activationNeed net.width odd b else b

theorem controlNeedOne_pos (v : ControlView) (t : ExtendedToken) {b : Nat}
    (hb : 0<b) : 0<controlNeedOne v t b := by
  cases v with
  | stable q =>
    cases q with
    | c0 =>
      cases t <;> simp [controlNeedOne,c0Need,padNeed] <;> omega
    | f =>
      cases t <;> simp [controlNeedOne,fNeed] <;> first | exact ceilPow_pos _ hb | omega
    | e => exact hb
    | f2 =>
      cases t <;> simp [controlNeedOne] <;> first | exact ceilPow_pos _ hb | omega
  | dormant v odd =>
    by_cases h : t=.first ∧ v.size≤1
    · simp [controlNeedOne,h,activationNeed]
      split
      · split <;> omega
      · omega
    · simpa [controlNeedOne,h] using hb

theorem controlNeedOne_sound (v : RecoveryView) (t : ExtendedToken) (ts : List ExtendedToken)
    {b : Nat} (hb : 0<b) (h : controlNeedOne v.control t b≤v.mainCapacity) :
    ∃ u us, recoveryViewStep v (t::ts)=some (u,us) ∧ b≤u.mainCapacity := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      obtain ⟨hg,hb'⟩ := c0Need_sound hb (show c0Need t b≤v.size from h)
      exact ⟨.stable t.c0Mode (v.c0Next t),ts,by simp [recoveryViewStep,hg],hb'⟩
    | f =>
      obtain ⟨hg,hb'⟩ := fNeed_sound hb (show fNeed t b≤v.size from h)
      exact ⟨.stable .f (v.fNext t),ts,by simp [recoveryViewStep,hg],hb'⟩
    | e =>
      refine ⟨eView t v,ts,rfl,?_⟩
      cases t <;> exact h
    | f2 =>
      cases t with
      | counter n =>
        exact ⟨.stable .f (v.push (.sealed (n+1))),ts,rfl,
          ceilPow_le_iff.1 (show ceilPow (n+1) b≤v.size from h)⟩
      | first => exact ⟨.stable .f (v.push .pass),ts,rfl,h⟩
      | second => exact ⟨.stable .f (v.push (.sealed 0)),ts,rfl,by simpa [RecoveryView.mainCapacity,RecoveryView.control,controlNeedOne,NetView.push] using h⟩
      | sealed n => exact ⟨initialDormant .two (n+1) false v,ts,rfl,h⟩
      | pass => exact ⟨initialDormant .two 1 true v,ts,rfl,h⟩
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · have h' : activationNeed v.localNet.width v.odd b≤v.tailNet.size := by
        simpa [RecoveryView.control,RecoveryView.mainCapacity,controlNeedOne,hg] using h
      obtain ⟨hd,hb'⟩ := activationNeed_sound hb h'
      exact ⟨.stable v.frontier v.activate,v.localNet.tokens.reverse++(.second::ts),
        by simp [recoveryViewStep,hg,hd],hb'⟩
    · refine ⟨.dormant {v with localNet:=v.localNet.fNext t},ts,
        by simp [recoveryViewStep,hg],?_⟩
      simpa [RecoveryView.control,RecoveryView.mainCapacity,controlNeedOne,hg] using h

/-- Backward evaluation along the guard-free control path.  A single
inequality at the start implies all numerical guards, even when a
dormant activation reinserts pending tokens. -/
def controlNeed (v : ControlView) (ts : List ExtendedToken) (b : Nat) : Nat :=
  match ts with
  | [] => b
  | t::rest =>
    let p := controlStep v t rest
    controlNeedOne v t (controlNeed p.1 p.2 b)
termination_by v.embed.workFuel ts
decreasing_by exact controlStep_fuel v t rest

theorem controlNeed_nil (v : ControlView) (b : Nat) : controlNeed v [] b=b := by
  rw [controlNeed]

theorem controlNeed_step (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) (b : Nat) :
    controlNeed v (t::ts) b=controlNeedOne v t
      (controlNeed (controlStep v t ts).1 (controlStep v t ts).2 b) := by
  rw [controlNeed]

theorem controlNeed_pos (v : ControlView) (ts : List ExtendedToken) {b : Nat} (hb : 0<b) :
    0<controlNeed v ts b := by
  cases ts with
  | nil => simpa [controlNeed_nil] using hb
  | cons t ts =>
    rw [controlNeed_step]
    apply controlNeedOne_pos
    exact controlNeed_pos _ _ hb
termination_by v.embed.workFuel ts
decreasing_by exact controlStep_fuel v t ts

theorem finishRecovery_capacity (v : RecoveryView) (ts : List ExtendedToken)
    {b : Nat} (hb : 0<b) (h : controlNeed v.control ts b≤v.mainCapacity) :
    ∃ u, finishRecovery v ts=some u ∧ b≤u.mainCapacity := by
  cases ts with
  | nil => exact ⟨v,finishRecovery_nil v,by simpa [controlNeed_nil] using h⟩
  | cons t ts =>
    let p := controlStep v.control t ts
    let c := controlNeed p.1 p.2 b
    have hc : 0<c := controlNeed_pos _ _ hb
    have hn : controlNeedOne v.control t c≤v.mainCapacity := by
      simpa only [controlNeed_step] using h
    obtain ⟨u,us,hu,hc'⟩ := controlNeedOne_sound v t ts hc hn
    have he : p=(u.control,us) := recoveryViewStep_control hu
    have hneed : controlNeed u.control us b≤u.mainCapacity := by
      simpa [c,he] using hc'
    obtain ⟨w,hw,hb'⟩ := finishRecovery_capacity u us hb hneed
    exact ⟨w,(finishRecovery_step hu).trans hw,hb'⟩
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

#print axioms netView_pad_lower
#print axioms fNeed_sound
#print axioms c0Need_sound
#print axioms activationNeed_sound
#print axioms controlNeedOne_sound
#print axioms finishRecovery_capacity
end H013Separator
