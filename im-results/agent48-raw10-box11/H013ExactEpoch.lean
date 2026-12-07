import H013ExactCredit

namespace H013Separator

theorem ceilPow_one (n : Nat) : ceilPow n 1=1 := by
  have H := ceilPow_pos n (by decide : 0<1)
  have K : ceilPow n 1≤1 := ceilPow_le_iff.2 (by rw [Nat.mul_one]; exact Nat.two_pow_pos n)
  omega

theorem pushSizeNeed_one (t : ExtendedToken) : pushSizeNeed t 1=1 := by
  cases t <;> simp [pushSizeNeed,ceilPow_one]

theorem exactNeedOne_one (v : ExactControl) (t : ExtendedToken) :
    exactNeedOne v t 1 =
      match v with
      | .stable .c0 => 3
      | .stable .f => if t=.first then 3 else 1
      | .stable .e | .stable .f2 => 1
      | .dormant net d _ => if t=.first ∧ net.size≤1 then 2*d.demand+1 else 1 := by
  cases v with
  | stable q => cases q <;> cases t <;> simp [exactNeedOne,pushSizeNeed_one,ceilPow_one]
  | dormant net d o =>
    by_cases h : t=.first ∧ net.size≤1 <;> simp [exactNeedOne,h,pushSizeNeed_one] <;> omega

theorem recoveryViewStep_positive {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken} (hv : 0<v.mainCredit)
    (h : recoveryViewStep v (t::ts)=some (u,us)) : 0<u.mainCredit := by
  suffices H : exactNeedOne v.exactControl t 1≤v.mainCredit by
    obtain ⟨w,ws,he,hb⟩ := (exactNeedOne_iff v t ts (by decide : 0<1)).2 H
    rw [h] at he
    obtain ⟨rfl,rfl⟩ := Option.some.inj he
    omega
  rw [exactNeedOne_one]
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · exact (v.credit_ge_size_iff (by decide : 0<2)).1 (by omega)
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases ht : t=.first
      · subst t
        by_cases hg : 1<v.size
        · exact (v.credit_ge_size_iff (by decide : 0<2)).1 (by omega)
        · simp [recoveryViewStep,show v.size≤1 by omega] at h
      · simpa [RecoveryView.exactControl,ht] using (show 1≤(RecoveryView.stable .f v).mainCredit by omega)
    | e => exact hv
    | f2 => exact hv
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · have H := (v.tailNet.credit_ge_size_iff (show 0<v.d.demand+1 by omega)).1 hf
        simp [RecoveryView.exactControl,hg,RecoveryView.mainCredit]
        omega
      · simp [recoveryViewStep,hg,hf] at h
    · simpa [RecoveryView.exactControl,hg] using (show 1≤(RecoveryView.dormant v).mainCredit by omega)

theorem finishRecovery_preserves_positive {v u : RecoveryView} {ts : List ExtendedToken}
    (hv : 0<v.mainCredit) (h : finishRecovery v ts=some u) : 0<u.mainCredit := by
  cases ts with
  | nil => rw [finishRecovery_nil] at h; cases h; exact hv
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      exact finishRecovery_preserves_positive (recoveryViewStep_positive hv he) h
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem finishRecovery_isSome_iff (v : RecoveryView) (ts : List ExtendedToken)
    (hv : 0<v.mainCredit) :
    (finishRecovery v ts).isSome ↔ exactNeed v.exactControl ts 1≤v.mainCredit := by
  rw [← finishRecovery_exactNeed v ts (by decide : 0<1)]
  constructor
  · intro h
    cases he : finishRecovery v ts with
    | none => simp [he] at h
    | some u =>
      exact ⟨u,rfl,finishRecovery_preserves_positive hv he⟩
  · rintro ⟨u,h,_⟩
    simp [h]

theorem rootViewClose_stable_iff (v : RecoveryView) :
    (∃ r, rootViewClose v=some (.stable .f r)) ↔ v.control.isStableSafe := by
  cases v with
  | stable q v =>
    cases q <;> simp [rootViewClose,RecoveryView.control,ControlView.isStableSafe,initialDormant]
  | dormant v => simp [rootViewClose,RecoveryView.control,ControlView.isStableSafe]

/-- An exact criterion for a stable root to have a stable successor.
There are precisely two independent arithmetic obligations: the
capacity-free terminal mode and the initial-credit threshold. -/
theorem stableEpoch_iff (v : NetView) :
    (∃ r, scalarEpoch (.stable .f v)=some (.stable .f r)) ↔
      (controlFinish (.stable .c0) v.epochTokens).isStableSafe ∧
        exactNeed (.stable .c0) v.epochTokens 1≤2^(v.width+1) := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  have hw : w.mainCredit=2^(v.width+1) := by
    simp [w,RecoveryView.mainCredit,NetView.credit,NetView.headDebt,Nat.pow_succ,Nat.mul_comm]
  have hp : 0<w.mainCredit := by rw [hw]; exact Nat.two_pow_pos _
  have hx : w.exactControl=.stable .c0 := rfl
  have hc : w.control=.stable .c0 := rfl
  have H := finishRecovery_isSome_iff w v.epochTokens hp
  rw [hx,hw] at H
  constructor
  · rintro ⟨r,hr⟩
    change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at hr
    cases he : finishRecovery w v.epochTokens with
    | none => simp [he] at hr
    | some u =>
      have hclose : rootViewClose u=some (.stable .f r) := by simpa [he] using hr
      have hmode := (rootViewClose_stable_iff u).1 ⟨r,hclose⟩
      have hproj := finishRecovery_control he
      rw [hc] at hproj
      exact ⟨hproj.symm ▸ hmode,H.1 (by simp [he])⟩
  · rintro ⟨hmode,hneed⟩
    have hsome := H.2 hneed
    cases he : finishRecovery w v.epochTokens with
    | none => simp [he] at hsome
    | some u =>
      have hproj := finishRecovery_control he
      rw [hc] at hproj
      obtain ⟨r,hr⟩ := (rootViewClose_stable_iff u).2 (hproj ▸ hmode)
      exact ⟨r,by change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r); simp [he,hr]⟩


/-- Credit needed before closing to obtain a stable root of size at
least a. F closes with a doubler, F2 with a zero-width seal. -/
def ControlView.closeNeed (v : ControlView) (a : Nat) : Option Nat :=
  match v with
  | .stable .f => some (4*a-3)
  | .stable .f2 => some (2*a-1)
  | _ => none

theorem ControlView.closeNeed_pos {v : ControlView} {a b : Nat}
    (ha : 0<a) (h : v.closeNeed a=some b) : 0<b := by
  cases v with
  | stable q => cases q <;> simp [ControlView.closeNeed] at h <;> omega
  | dormant v odd => simp [ControlView.closeNeed] at h

theorem rootViewClose_target_iff (v : RecoveryView) (a : Nat) (ha : 0<a) :
    (∃ r, rootViewClose v=some (.stable .f r) ∧ a≤r.size) ↔
      ∃ b, v.control.closeNeed a=some b ∧ b≤v.mainCredit := by
  cases v with
  | stable q v =>
    cases q with
    | c0 => simp [rootViewClose,RecoveryView.control,ControlView.closeNeed]
    | e => simp [rootViewClose,RecoveryView.control,ControlView.closeNeed,initialDormant]
    | f =>
      simp [rootViewClose,RecoveryView.control,ControlView.closeNeed,RecoveryView.mainCredit,NetView.push]
      have H := v.credit_ge_size_iff (show 0<2*a-1 by omega)
      omega
    | f2 =>
      simp [rootViewClose,RecoveryView.control,ControlView.closeNeed,RecoveryView.mainCredit,NetView.push]
      have H := v.credit_ge_size_iff ha
      omega
  | dormant v => simp [rootViewClose,RecoveryView.control,ControlView.closeNeed]

/-- Every positive stable output-size target is decidable by a single
backward threshold, with no simulation of the main register needed. -/
theorem stableEpoch_target_iff (v : NetView) (a : Nat) (ha : 0<a) :
    (∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧ a≤r.size) ↔
      ∃ b, (controlFinish (.stable .c0) v.epochTokens).closeNeed a=some b ∧
        exactNeed (.stable .c0) v.epochTokens b≤2^(v.width+1) := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  have hw : w.mainCredit=2^(v.width+1) := by
    simp [w,RecoveryView.mainCredit,NetView.credit,NetView.headDebt,Nat.pow_succ,Nat.mul_comm]
  have hx : w.exactControl=.stable .c0 := rfl
  have hc : w.control=.stable .c0 := rfl
  constructor
  · rintro ⟨r,hr,ha'⟩
    change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at hr
    cases he : finishRecovery w v.epochTokens with
    | none => simp [he] at hr
    | some u =>
      have hclose : rootViewClose u=some (.stable .f r) := by simpa [he] using hr
      obtain ⟨b,hb,hc'⟩ := (rootViewClose_target_iff u a ha).1 ⟨r,hclose,ha'⟩
      have hproj := finishRecovery_control he
      rw [hc] at hproj
      refine ⟨b,by rw [hproj]; exact hb,?_⟩
      have H := (finishRecovery_exactNeed w v.epochTokens (ControlView.closeNeed_pos ha hb)).1 ⟨u,he,hc'⟩
      simpa only [hx,hw] using H
  · rintro ⟨b,hb,hneed⟩
    have hp := ControlView.closeNeed_pos ha hb
    obtain ⟨u,he,hc'⟩ := (finishRecovery_exactNeed w v.epochTokens hp).2 (by simpa only [hx,hw] using hneed)
    have hproj := finishRecovery_control he
    rw [hc] at hproj
    obtain ⟨r,hr,ha'⟩ := (rootViewClose_target_iff u a ha).2 ⟨b,by rwa [← hproj],hc'⟩
    exact ⟨r,by change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r); simp [he,hr],ha'⟩

/-- Exact stable successor size, expressed as adjacent threshold tests.
In particular, testing the nominal power-of-four target is now
necessary and sufficient, not merely a sufficient reserve estimate. -/
theorem stableEpoch_size_iff (v : NetView) (a : Nat) (ha : 0<a) :
    (∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧ a=r.size) ↔
      (∃ b, (controlFinish (.stable .c0) v.epochTokens).closeNeed a=some b ∧
        exactNeed (.stable .c0) v.epochTokens b≤2^(v.width+1)) ∧
      ¬ (∃ b, (controlFinish (.stable .c0) v.epochTokens).closeNeed (a+1)=some b ∧
        exactNeed (.stable .c0) v.epochTokens b≤2^(v.width+1)) := by
  rw [← stableEpoch_target_iff v a ha,← stableEpoch_target_iff v (a+1) (by omega)]
  constructor
  · rintro ⟨r,hr,he⟩
    refine ⟨⟨r,hr,by omega⟩,?_⟩
    rintro ⟨u,hu,hu'⟩
    rw [hr] at hu
    cases hu
    omega
  · rintro ⟨⟨r,hr,hge⟩,hn⟩
    have hlt : ¬ a+1≤r.size := fun h => hn ⟨r,hr,h⟩
    exact ⟨r,hr,by omega⟩

#print axioms stableEpoch_target_iff
#print axioms stableEpoch_size_iff

#print axioms finishRecovery_isSome_iff
#print axioms stableEpoch_iff
end H013Separator
