import H013RecoveryFuel

namespace H013Separator

/-- Exact, terminating root-recovery evaluator. It stops only when the
pending list is empty or an explicit scalar guard fails. -/
def finishRecovery (v : RecoveryView) (ts : List ExtendedToken) : Option RecoveryView :=
  match ts with
  | [] => some v
  | t::rest =>
    match h : recoveryViewStep v (t::rest) with
    | none => none
    | some (u,us) => finishRecovery u us
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel h

theorem finishRecovery_nil (v : RecoveryView) : finishRecovery v []=some v := by
  rw [finishRecovery]

theorem finishRecovery_step {v u : RecoveryView} {ts us : List ExtendedToken}
    (h : recoveryViewStep v ts=some (u,us)) :
    finishRecovery v ts=finishRecovery u us := by
  cases ts with
  | nil => simp [recoveryViewStep] at h
  | cons t ts =>
    rw [finishRecovery]
    split
    · rename_i he; rw [h] at he; contradiction
    · rename_i w ws he; rw [h] at he; cases he; rfl

theorem finishRecovery_reach {v u : RecoveryView} {ts us : List ExtendedToken}
    (h : RecoveryViewReach v ts u us) : finishRecovery v ts=finishRecovery u us := by
  induction h with
  | refl => rfl
  | step _ hs ih => rw [ih,finishRecovery_step hs]

/-- Every evaluated successful recovery has a finite scalar path,
not merely a terminal value from a numeric shortcut. -/
theorem finishRecovery_sound (v : RecoveryView) (ts : List ExtendedToken) (u : RecoveryView)
    (h : finishRecovery v ts=some u) :
    ∃ n, scalarRun n (.recovering v ts)=some (.recovering u []) := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    exact ⟨0,rfl⟩
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      obtain ⟨n,hn⟩ := finishRecovery_sound w ws u h
      exact ⟨n+1,by simpa [scalarRun,scalarStep,he] using hn⟩
termination_by v.workFuel ts
decreasing_by
  exact recoveryViewStep_fuel (by subst_vars; assumption)

/-- One complete A4 epoch, now a genuine total Option-valued function.
None means a scalar obstruction, not a raw halt. -/
def scalarEpoch (v : RecoveryView) : Option RecoveryView := do
  let (s,ts) ← rootViewReset v
  let u ← finishRecovery s ts
  rootViewClose u

theorem scalarEpoch_sound {v u : RecoveryView} (h : scalarEpoch v=some u) :
    ∃ n, 0<n ∧ scalarRun n (.root v)=some (.root u) := by
  unfold scalarEpoch at h
  cases he : rootViewReset v with
  | none => simp [he] at h
  | some p =>
    obtain ⟨w,ws⟩ := p
    cases hf : finishRecovery w ws with
    | none => simp [he,hf] at h
    | some z =>
      simp [he,hf] at h
      obtain ⟨n,hn⟩ := finishRecovery_sound w ws z hf
      refine ⟨(n+1)+1,by omega,?_⟩
      rw [scalarRun_add,show scalarRun (n+1) (.root v)=some (.recovering z []) by
        simpa [scalarRun,scalarStep,he] using hn]
      simp [scalarRun,scalarStep,h]

/-- An invariant on complete root epochs suffices for source-level
nonhalting; intermediate states no longer need to satisfy it. -/
theorem epoch_invariant_no_halt (P : RecoveryView → Prop) (v : RecoveryView)
    (hstart : lateScalarRoot=.root v) (h0 : P v)
    (hs : ∀ s, P s → ∃ t, scalarEpoch s=some t ∧ P t) :
    ∀ n, ¬ RawHalt n (decode start) := by
  apply late_scalar_total_no_halt
  rw [hstart]
  have H (n : Nat) (s : RecoveryView) (hp : P s) :
      (scalarRun n (.root s)).isSome := by
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      obtain ⟨t,ht,hp'⟩ := hs s hp
      obtain ⟨k,hk,hpath⟩ := scalarEpoch_sound ht
      by_cases hnk : k≤n
      · rw [show n=k+(n-k) by omega,scalarRun_add,hpath]
        exact ih (n-k) (by omega) t hp'
      · obtain ⟨z,hz⟩ := scalarRun_prefix (a:=n) (b:=k-n)
          (s:=.root s) (v:=.root t) (by rwa [show n+(k-n)=k by omega])
        simp [hz]
  exact fun n => H n v h0

#print axioms finishRecovery_sound
#print axioms scalarEpoch_sound
#print axioms epoch_invariant_no_halt
end H013Separator
