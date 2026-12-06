import H013SuffixRank

namespace H013Separator

/-- All failures of the executable scalar calculus are explicit. A
failed guard is not itself a halting instruction of the raw machine. -/
inductive ScalarObstruction : ScalarState → Prop where
  | terminalC0 (v : NetView) : ScalarObstruction (.recovering (.stable .c0 v) [])
  | smallC0 (v : NetView) (t : ExtendedToken) (ts : List ExtendedToken) :
      v.size≤1 → ScalarObstruction (.recovering (.stable .c0 v) (t::ts))
  | smallF (v : NetView) (ts : List ExtendedToken) :
      v.size≤1 → ScalarObstruction (.recovering (.stable .f v) (.first::ts))
  | dormantCarry (v : DormantView) (ts : List ExtendedToken) :
      v.localNet.size≤1 → v.tailNet.size≤v.d.demand →
      ScalarObstruction (.recovering (.dormant v) (.first::ts))
  | dormantRoot (v : DormantView) :
      v.tailNet.size≤v.d.demand → ScalarObstruction (.root (.dormant v))

theorem scalarStep_obstruction {s : ScalarState} (hv : s.endSafe)
    (h : scalarStep s=none) : ScalarObstruction s := by
  cases s with
  | root r =>
    cases r with
    | stable q r =>
      cases q <;> simp [ScalarState.endSafe,RootEndSafe] at hv
      simp [scalarStep,rootViewReset] at h
    | dormant r =>
      by_cases hg : r.d.demand<r.tailNet.size
      · simp [scalarStep,rootViewReset,hg] at h
      · exact .dormantRoot r (by omega)
  | recovering s ts =>
    cases ts with
    | nil =>
      cases s with
      | stable q s =>
        cases q <;> simp [scalarStep,rootViewClose] at h
        exact .terminalC0 s
      | dormant s => simp [scalarStep,rootViewClose] at h
    | cons t ts =>
      cases s with
      | stable q s =>
        cases q with
        | c0 =>
          by_cases hf : 1<s.size
          · simp [scalarStep,recoveryViewStep,hf] at h
          · exact .smallC0 s t ts (by omega)
        | f =>
          by_cases hf : t=.first ∧ s.size≤1
          · obtain ⟨rfl,hsmall⟩ := hf
            exact .smallF s ts hsmall
          · simp [scalarStep,recoveryViewStep,hf] at h
        | e => simp [scalarStep,recoveryViewStep] at h
        | f2 => cases t <;> simp [scalarStep,recoveryViewStep] at h
      | dormant s =>
        by_cases hf : t=.first ∧ s.localNet.size≤1
        · by_cases hg : s.d.demand<s.tailNet.size
          · simp [scalarStep,recoveryViewStep,hf,hg] at h
          · obtain ⟨rfl,hsmall⟩ := hf
            exact .dormantCarry s ts hsmall (by omega)
        · simp [scalarStep,recoveryViewStep,hf] at h

/-- Any primitive halt implies a reachable arithmetic guard failure,
in no more scalar steps than the primitive halt clock. Unlike the
older credit boundary, this statement uses the authentic signature
at every reset, and every preceding arithmetic step is executable. -/
theorem blank_halt_scalar_obstruction (n : Nat) (hh : RawHalt n (decode start)) :
    ∃ m v, m≤n ∧ scalarRun m firstScalarState=some v ∧ ScalarObstruction v := by
  have H (k : Nat) (s : ScalarShape) (hi : Inv s.state) (hv : s.valid)
      (he : s.view.endSafe) (hh : RawHalt k (decode s.state)) :
      ∃ m v, m≤k ∧ scalarRun m s.view=some v ∧ ScalarObstruction v := by
    induction k using Nat.strongRecOn generalizing s with
    | ind k ih =>
      cases hs : scalarStep s.view with
      | none => exact ⟨0,s.view,by omega,rfl,scalarStep_obstruction he hs⟩
      | some v =>
        obtain ⟨t,K,ht,htv,hK,hpath⟩ := scalarStep_sound s hv v hs
        obtain ⟨hi',hrun⟩ := path_sound hi hpath
        obtain ⟨hKn,hhalt⟩ := rawHalt_after hh hrun
        have hse := scalarStep_endSafe he hs
        obtain ⟨m,w,hm,hr,hobs⟩ := ih (k-K) (by omega) t hi' ht (htv ▸ hse) hhalt
        refine ⟨m+1,w,by omega,?_,hobs⟩
        simpa [scalarRun,hs,htv] using hr
  obtain ⟨hkn,hhalt⟩ := rawHalt_after hh firstCreditRoot_run
  obtain ⟨m,v,hm,hr,hobs⟩ := H (n-432) firstScalarShape
    (firstScalarShape_state ▸ firstCreditRoot_inv) firstScalarShape_valid
    firstScalarState_endSafe (firstScalarShape_state ▸ hhalt)
  exact ⟨m,v,by omega,hr,hobs⟩

#print axioms blank_halt_scalar_obstruction
end H013Separator
