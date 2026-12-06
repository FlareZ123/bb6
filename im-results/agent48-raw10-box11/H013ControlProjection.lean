import H013EpochMap

namespace H013Separator

/-- The part of a recovery which determines its terminal control mode,
independent of the stable capacity and dormant latent tail. -/
inductive ControlView where
  | stable (q : RecoveryMode)
  | dormant (localNet : NetView) (odd : Bool)
  deriving DecidableEq, Repr

def RecoveryView.control : RecoveryView → ControlView
  | .stable q _ => .stable q
  | .dormant v => .dormant v.localNet v.odd

def ControlView.embed : ControlView → RecoveryView
  | .stable q => .stable q ⟨[],2,2⟩
  | .dormant v o => .dormant ⟨v,.bare,o,⟨[],2,2⟩⟩

theorem ControlView.embed_control (v : ControlView) : v.embed.control=v := by
  cases v <;> rfl

theorem RecoveryView.control_fuel (v : RecoveryView) (ts : List ExtendedToken) :
    v.control.embed.workFuel ts=v.workFuel ts := by
  cases v <;> rfl

def ControlView.freshDormant (w : Nat) (odd : Bool) : ControlView :=
  .dormant ⟨[],2^(w-1),w⟩ odd

def controlStep (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    ControlView × List ExtendedToken :=
  match v with
  | .stable .c0 => (.stable t.c0Mode,ts)
  | .stable .f => (.stable .f,ts)
  | .stable .e =>
    (match t with
      | .counter n => ControlView.freshDormant (n+2) false
      | .sealed n => .freshDormant (n+1) false
      | .first => .freshDormant 1 true
      | .second => .freshDormant 1 false
      | .pass => .freshDormant 1 true,ts)
  | .stable .f2 =>
    (match t with
      | .sealed n => ControlView.freshDormant (n+1) false
      | .pass => .freshDormant 1 true
      | _ => .stable .f,ts)
  | .dormant net odd =>
    if t=.first ∧ net.size≤1 then
      (.stable (if odd then .e else .c0),net.tokens.reverse++(.second::ts))
    else (.dormant (net.fNext t) odd,ts)

/-- Dropping capacity guards does not alter any successful transition. -/
theorem recoveryViewStep_control {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us)) :
    controlStep v.control t ts=(u.control,us) := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
    | e =>
      simp [recoveryViewStep] at h
      obtain ⟨rfl,rfl⟩ := h
      cases t <;> rfl
    | f2 =>
      cases t <;> simp [recoveryViewStep] at h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [RecoveryView.control,controlStep,hg,DormantView.frontier]
      · simp [recoveryViewStep,hg,hf] at h
    · simp [recoveryViewStep,hg] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [RecoveryView.control,controlStep,hg]

private theorem embed_step_exists (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    ∃ u us, recoveryViewStep v.embed (t::ts)=some (u,us) := by
  cases v with
  | stable q =>
    cases q <;> cases t <;> simp [ControlView.embed,recoveryViewStep]
  | dormant v odd =>
    by_cases hg : t=.first ∧ v.size≤1 <;> simp [ControlView.embed,recoveryViewStep,hg,ActivationKind.demand]

theorem controlStep_fuel (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    let (u,us) := controlStep v t ts
    u.embed.workFuel us < v.embed.workFuel (t::ts) := by
  obtain ⟨u,us,h⟩ := embed_step_exists v t ts
  have hc := recoveryViewStep_control h
  rw [ControlView.embed_control] at hc
  rw [hc]
  simp only
  rw [RecoveryView.control_fuel]
  exact recoveryViewStep_fuel h

/-- A total guard-free evaluator of terminal control, justified by the
same well-founded ranking as the exact scalar recovery. -/
def controlFinish (v : ControlView) (ts : List ExtendedToken) : ControlView :=
  match ts with
  | [] => v
  | t::rest =>
    let p := controlStep v t rest
    controlFinish p.1 p.2
termination_by v.embed.workFuel ts
decreasing_by exact controlStep_fuel v t rest

theorem controlFinish_nil (v : ControlView) : controlFinish v []=v := by
  rw [controlFinish]

theorem controlFinish_step (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    controlFinish v (t::ts)=controlFinish (controlStep v t ts).1 (controlStep v t ts).2 := by
  rw [controlFinish]

theorem finishRecovery_control {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) : controlFinish v.control ts=u.control := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    exact controlFinish_nil _
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      rw [controlFinish_step,recoveryViewStep_control he]
      exact finishRecovery_control h
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem controlFinish_f (ts : List ExtendedToken) : controlFinish (.stable .f) ts=.stable .f := by
  induction ts with
  | nil => exact controlFinish_nil _
  | cons t ts ih => rw [controlFinish_step]; exact ih

#print axioms controlStep_fuel
#print axioms finishRecovery_control
end H013Separator
