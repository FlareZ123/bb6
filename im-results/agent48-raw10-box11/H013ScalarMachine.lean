import H013RootView

namespace H013Separator

inductive ScalarState where
  | root (v : RecoveryView)
  | recovering (v : RecoveryView) (ts : List ExtendedToken)
  deriving DecidableEq, Repr

def scalarStep : ScalarState → Option ScalarState
  | .root v => (rootViewReset v).map (fun p => .recovering p.1 p.2)
  | .recovering v [] => (rootViewClose v).map .root
  | .recovering v (t::ts) => (recoveryViewStep v (t::ts)).map (fun p => .recovering p.1 p.2)

inductive ScalarShape where
  | root (r : RootShape)
  | recovering (s : RecoveryShape) (ts : List ExtendedToken)

def ScalarShape.state : ScalarShape → State
  | .root r => r.state
  | .recovering s ts => offer (s.state []) ((ts.map ExtendedToken.word).flatten++closeWord)

def ScalarShape.view : ScalarShape → ScalarState
  | .root r => .root r.view
  | .recovering s ts => .recovering s.view ts

def ScalarShape.valid : ScalarShape → Prop
  | .root r => r.valid
  | .recovering s _ => s.valid

theorem scalarStep_sound (s : ScalarShape) (hv : s.valid)
    (v : ScalarState) (hstep : scalarStep s.view=some v) :
    ∃ (t : ScalarShape) (K : Nat), t.valid ∧ t.view=v ∧ 0<K ∧ Path K s.state t.state := by
  cases s with
  | root r =>
    cases h : rootViewReset r.view with
    | none => simp [ScalarShape.view,scalarStep,h] at hstep
    | some p =>
      obtain ⟨w,ts⟩ := p
      simp [ScalarShape.view,scalarStep,h] at hstep
      subst v
      obtain ⟨s,k,hs,he,hk,hpath⟩ := rootViewReset_sound r hv w ts h
      exact ⟨.recovering s ts,k,hs,by simp [ScalarShape.view,he],hk,hpath⟩
  | recovering s ts =>
    cases ts with
    | nil =>
      cases h : rootViewClose s.view with
      | none => simp [ScalarShape.view,scalarStep,h] at hstep
      | some w =>
        simp [ScalarShape.view,scalarStep,h] at hstep
        subst v
        obtain ⟨r,k,hr,he,hk,hpath⟩ := rootViewClose_sound s hv w h
        exact ⟨.root r,k,hr,by simp [ScalarShape.view,he],hk,by simpa [ScalarShape.state] using hpath⟩
    | cons t ts =>
      cases h : recoveryViewStep s.view (t::ts) with
      | none => simp [ScalarShape.view,scalarStep,h] at hstep
      | some p =>
        obtain ⟨w,us⟩ := p
        simp [ScalarShape.view,scalarStep,h] at hstep
        subst v
        obtain ⟨r,k,hr,he,hk,hpath⟩ := recoveryViewStep_sound s (t::ts) us w [] closeWord (by simp [GoodWord]) hv h
        exact ⟨.recovering r us,k,hr,by simp [ScalarShape.view,he],hk,hpath⟩

def firstScalarShape : ScalarShape := .root (.stable [.double] [false,true,false,false])

def firstScalarState : ScalarState := firstScalarShape.view

theorem firstScalarShape_valid : firstScalarShape.valid := by
  constructor <;> decide

theorem firstScalarShape_state : firstScalarShape.state=firstCreditRoot := rfl

/-- A purely arithmetic inductive invariant for the small scalar machine
is sufficient for the original blank-tape H013 nonhalting theorem. No
termination or clock bound on an individual recovery is required. -/
theorem scalar_invariant_no_halt (P : ScalarState → Prop)
    (h0 : P firstScalarState)
    (hs : ∀ s, P s → ∃ t, scalarStep s=some t ∧ P t) :
    ∀ n, ¬ RawHalt n (decode start) := by
  have H (n : Nat) (s : ScalarShape) (hi : Inv s.state) (hv : s.valid)
      (hp : P s.view) : ¬ RawHalt n (decode s.state) := by
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      intro hh
      obtain ⟨v,hv',hp'⟩ := hs s.view hp
      obtain ⟨t,K,ht,he,hK,hpath⟩ := scalarStep_sound s hv v hv'
      obtain ⟨hi',hrun⟩ := path_sound hi hpath
      obtain ⟨hKn,hhalt⟩ := rawHalt_after hh hrun
      exact ih (n-K) (by omega) t hi' ht (he ▸ hp') hhalt
  intro n hh
  obtain ⟨hkn,hhalt⟩ := rawHalt_after hh firstCreditRoot_run
  exact H (n-432) firstScalarShape (firstScalarShape_state ▸ firstCreditRoot_inv)
    firstScalarShape_valid h0 (firstScalarShape_state ▸ hhalt)

def scalarRun : Nat → ScalarState → Option ScalarState
  | 0,s => some s
  | n+1,s => (scalarStep s).bind (scalarRun n)

theorem scalarRun_succ_exists {s : ScalarState} {n : Nat}
    (h : (scalarRun (n+1) s).isSome) :
    ∃ t, scalarStep s=some t ∧ (scalarRun n t).isSome := by
  cases he : scalarStep s with
  | none => simp [scalarRun,he] at h
  | some t => exact ⟨t,rfl,by simpa [scalarRun,he] using h⟩

/-- An infinite executable arithmetic orbit alone rules out raw halting.
This does not assert that the orbit is infinite. -/
theorem scalar_total_no_halt (h : ∀ n, (scalarRun n firstScalarState).isSome) :
    ∀ n, ¬ RawHalt n (decode start) := by
  apply scalar_invariant_no_halt (fun s => ∀ n, (scalarRun n s).isSome) h
  intro s hs
  obtain ⟨t,ht,_⟩ := scalarRun_succ_exists (hs 1)
  refine ⟨t,ht,fun n => ?_⟩
  obtain ⟨u,hu,h⟩ := scalarRun_succ_exists (hs (n+1))
  rw [ht] at hu
  cases hu
  exact h

#print axioms scalarStep_sound
#print axioms scalar_invariant_no_halt
#print axioms scalar_total_no_halt
end H013Separator
