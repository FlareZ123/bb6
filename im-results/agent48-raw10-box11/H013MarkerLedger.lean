import H013NumericPrefix

namespace H013Separator

/-- A marker is a sealed or pass frame; ordinary counters and
binary doubler phases have zero marker weight. -/
def ExtendedToken.marker : ExtendedToken → Nat
  | .sealed _ | .pass => 1
  | _ => 0

def markerCount : List ExtendedToken → Nat
  | [] => 0
  | t::ts => t.marker+markerCount ts

theorem markerCount_append (ts us : List ExtendedToken) :
    markerCount (ts++us)=markerCount ts+markerCount us := by
  induction ts with
  | nil => simp [markerCount]
  | cons t ts ih => simp [markerCount,ih,Nat.add_assoc]

theorem markerCount_reverse (ts : List ExtendedToken) :
    markerCount ts.reverse=markerCount ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.reverse_cons,markerCount_append,ih,markerCount,Nat.add_comm]

theorem markerCount_bits (s n : Nat) : markerCount (aExceptionBits s n)=0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [aExceptionBits]
    split <;> simp [markerCount,ExtendedToken.marker,ih]

theorem NetView.push_markers (v : NetView) (t : ExtendedToken) :
    markerCount (v.push t).tokens=markerCount v.tokens+t.marker := by
  cases t <;> by_cases hp : v.size%2=0 <;>
    simp [NetView.push,markerCount,ExtendedToken.marker,hp] <;> omega

theorem NetView.pad_markers (v : NetView) (n : Nat) :
    markerCount (v.pad n).tokens=markerCount v.tokens := by
  cases v with
  | mk ts s w =>
    cases ts with
    | nil => rfl
    | cons t ts => cases t <;> rfl

theorem NetView.fNext_markers (v : NetView) (t : ExtendedToken) :
    markerCount (v.fNext t).tokens=markerCount v.tokens+t.marker := by
  by_cases h : t=.first
  · simp [NetView.fNext,h,NetView.push_markers,NetView.advance,ExtendedToken.marker]
  · simp [NetView.fNext,h,NetView.push_markers]

/-- The outstanding right to emit the final F2 marker is one.
E has one additional unit which pays for its eventual even activation. -/
def RecoveryMode.markerCredit : RecoveryMode → Nat
  | .c0 | .f2 => 1
  | .e => 2
  | .f => 0

def RecoveryView.markBudget (v : RecoveryView) (ts : List ExtendedToken) : Nat :=
  match v with
  | .stable q v => markerCount v.tokens+markerCount ts+q.markerCredit
  | .dormant v =>
    markerCount v.tailNet.tokens+(v.d.token v.localNet.width v.odd).marker+
      markerCount v.localNet.tokens+markerCount ts+v.frontier.markerCredit

/-- Every charged event consumes exactly one marker-budget unit.
Ordinary dormant buffering and replay, including the latent
delimiter marker, preserve the budget. -/
theorem recoveryViewStep_markerBudget {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us)) :
    u.markBudget us+v.control.chargeGain t=v.markBudget (t::ts) := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> simp [RecoveryView.markBudget,RecoveryView.control,ControlView.chargeGain,
          NetView.c0Next,NetView.push_markers,NetView.pad_markers,NetView.advance,
          ExtendedToken.c0Mode,ExtendedToken.marker,markerCount,RecoveryMode.markerCredit] <;> omega
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> simp [RecoveryView.markBudget,RecoveryView.control,ControlView.chargeGain,
          NetView.fNext_markers,ExtendedToken.marker,markerCount,RecoveryMode.markerCredit] <;> omega
    | e =>
      simp [recoveryViewStep] at h
      obtain ⟨rfl,rfl⟩ := h
      cases t <;> simp [RecoveryView.markBudget,RecoveryView.control,ControlView.chargeGain,
        eView,initialDormant,DormantView.frontier,ActivationKind.token,
        ExtendedToken.marker,markerCount,RecoveryMode.markerCredit] <;> omega
    | f2 =>
      cases t <;> simp [recoveryViewStep] at h
      all_goals obtain ⟨rfl,rfl⟩ := h
      all_goals simp [RecoveryView.markBudget,RecoveryView.control,ControlView.chargeGain,
        NetView.push_markers,initialDormant,DormantView.frontier,ActivationKind.token,
        ExtendedToken.marker,markerCount,RecoveryMode.markerCredit] <;> omega
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨rfl,_⟩ := hg
        simp [RecoveryView.markBudget,RecoveryView.control,ControlView.chargeGain,
          DormantView.activate,NetView.push_markers,NetView.advance,markerCount_append,
          markerCount_reverse,markerCount,ExtendedToken.marker] <;> omega
      · simp [recoveryViewStep,hg,hf] at h
    · simp [recoveryViewStep,hg] at h
      obtain ⟨rfl,rfl⟩ := h
      have hw : (v.localNet.fNext t).width=v.localNet.width := by
        by_cases ht : t=.first <;> simp [NetView.fNext,ht,NetView.advance,NetView.push_width] 
      simp [RecoveryView.markBudget,RecoveryView.control,ControlView.chargeGain,
        NetView.fNext_markers,DormantView.frontier,hw,markerCount] <;> omega

theorem finishRecovery_markerBudget {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) :
    u.markBudget []+controlGain v.control ts=v.markBudget ts := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    simp [controlGain_nil]
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      have H := finishRecovery_markerBudget h
      have K := recoveryViewStep_markerBudget he
      rw [controlGain_step,recoveryViewStep_control he]
      simp only [Prod.fst,Prod.snd]
      omega
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem rootViewClose_markers {u : RecoveryView} {r : NetView}
    (h : rootViewClose u=some (.stable .f r)) :
    markerCount r.tokens=u.markBudget [] := by
  cases u with
  | dormant v => simp [rootViewClose] at h
  | stable q v =>
    cases q <;> simp [rootViewClose,initialDormant] at h
    all_goals subst r
    all_goals simp [NetView.push_markers,RecoveryView.markBudget,markerCount,
      ExtendedToken.marker,RecoveryMode.markerCredit]

/-- Exact per-epoch marker conservation, with no saturation
assumption: the new root's marker count plus its charge gain equals
the old root's marker count plus one. -/
theorem stableEpoch_marker_ledger {v r : NetView}
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    markerCount r.tokens+controlGain (.stable .c0) v.epochTokens=
      markerCount v.tokens+1 := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at h
  cases he : finishRecovery w v.epochTokens with
  | none => simp [he] at h
  | some u =>
    have H := finishRecovery_markerBudget he
    have hc : rootViewClose u=some (.stable .f r) := by simpa [he] using h
    rw [← rootViewClose_markers hc] at H
    simpa [w,RecoveryView.control,RecoveryView.markBudget,NetView.epochTokens,
      markerCount,markerCount_append,markerCount_reverse,markerCount_bits,
      RecoveryMode.markerCredit] using H

#print axioms recoveryViewStep_markerBudget
#print axioms stableEpoch_marker_ledger

def RecoveryView.markerReady : RecoveryView → Prop
  | .stable .f v => 0<markerCount v.tokens
  | _ => True

theorem recoveryViewStep_markerReady {v u : RecoveryView} {ts us : List ExtendedToken}
    (h : recoveryViewStep v ts=some (u,us)) (hv : v.markerReady) :
    u.markerReady := by
  cases ts with
  | nil => simp [recoveryViewStep] at h
  | cons t ts =>
    cases v with
    | stable q v =>
      cases q with
      | c0 =>
        by_cases hg : 1<v.size
        · simp [recoveryViewStep,hg] at h
          obtain ⟨rfl,rfl⟩ := h
          cases t <;> simp [RecoveryView.markerReady,ExtendedToken.c0Mode]
        · simp [recoveryViewStep,hg] at h
      | f =>
        by_cases hg : t=.first ∧ v.size≤1
        · simp [recoveryViewStep,hg] at h
        · simp [recoveryViewStep,hg] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [RecoveryView.markerReady,NetView.fNext_markers] at *
          omega
      | e =>
        simp [recoveryViewStep] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> simp [eView,initialDormant,RecoveryView.markerReady]
      | f2 =>
        cases t <;> simp [recoveryViewStep] at h
        all_goals obtain ⟨rfl,rfl⟩ := h
        all_goals simp [RecoveryView.markerReady,initialDormant,NetView.push_markers,ExtendedToken.marker]
    | dormant v =>
      by_cases hg : t=.first ∧ v.localNet.size≤1
      · by_cases hf : v.d.demand<v.tailNet.size
        · simp [recoveryViewStep,hg,hf] at h
          obtain ⟨rfl,rfl⟩ := h
          cases hv' : v.odd <;> simp [DormantView.frontier,hv',RecoveryView.markerReady]
        · simp [recoveryViewStep,hg,hf] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        trivial

theorem finishRecovery_markerReady {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) (hv : v.markerReady) :
    u.markerReady := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    exact hv
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      exact finishRecovery_markerReady h (recoveryViewStep_markerReady he hv)
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem stableEpoch_marker_pos {v r : NetView}
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    0<markerCount r.tokens := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at h
  cases he : finishRecovery w v.epochTokens with
  | none => simp [he] at h
  | some u =>
    have hu := finishRecovery_markerReady he (by trivial)
    have hc : rootViewClose u=some (.stable .f r) := by simpa [he] using h
    rw [rootViewClose_markers hc]
    cases u with
    | dormant v => simp [rootViewClose] at hc
    | stable q v =>
      cases q with
      | c0 => simp [rootViewClose] at hc
      | e => simp [rootViewClose,initialDormant] at hc
      | f => simpa [RecoveryView.markBudget,RecoveryView.markerReady,markerCount,RecoveryMode.markerCredit] using hu
      | f2 => simp [RecoveryView.markBudget,markerCount,RecoveryMode.markerCredit]

theorem stableEpoch_gain_bound {v r : NetView}
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    controlGain (.stable .c0) v.epochTokens≤markerCount v.tokens := by
  have H := stableEpoch_marker_ledger h
  have K := stableEpoch_marker_pos h
  omega

/-- A conservation law for nominal capacity exponent and marker count. -/
theorem stableEpoch_exp_marker {v r : NetView}
    (hn : v.nominalExp=(v.size.log2:Int))
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    r.nominalExp+2*(markerCount r.tokens:Int)=2*(markerCount v.tokens:Int)+4 := by
  have H := stableEpoch_marker_ledger h
  have K := stableEpoch_exp h
  omega

theorem stableEpoch_exp_bound {v r : NetView}
    (hn : v.nominalExp=(v.size.log2:Int))
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    r.nominalExp≤2*(markerCount v.tokens:Int)+2 := by
  have H := stableEpoch_exp_marker hn h
  have K := stableEpoch_marker_pos h
  omega

#print axioms stableEpoch_marker_pos
#print axioms stableEpoch_exp_marker
#print axioms stableEpoch_exp_bound

end H013Separator
