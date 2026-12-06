import H013ScalarMachine

namespace H013Separator

/-- A stable terminal E can only be produced by consuming a final pass
token, or by an odd dormant reset with an empty continuation. Neither
is compatible with an authenticated A4 root closure. -/
def RecoveryView.isE : RecoveryView → Prop
  | .stable .e _ => True
  | _ => False

def RootEndSafe : RecoveryView → Prop
  | .stable .f v => v.tokens.head? ≠ none ∧ v.tokens.head? ≠ some .pass
  | .dormant v => v.localNet.tokens.head? ≠ some .pass ∧
      (v.localNet.tokens=[] → v.odd=false)
  | _ => False

def RecoveryEndSafe (v : RecoveryView) (ts : List ExtendedToken) : Prop :=
  ts.getLast? ≠ some .pass ∧ (ts=[] → ¬ v.isE)

def ScalarState.endSafe : ScalarState → Prop
  | .root v => RootEndSafe v
  | .recovering v ts => RecoveryEndSafe v ts

theorem aExceptionBits_nonpass (s n : Nat) :
    (aExceptionBits s n).getLast? ≠ some .pass := by
  induction n generalizing s with
  | zero => simp [aExceptionBits]
  | succ n ih =>
    simp only [aExceptionBits,List.getLast?_cons]
    cases h : (aExceptionBits (s/2) n).getLast? with
    | none => split <;> decide
    | some t =>
      have H := ih (s/2)
      simpa [h] using H

theorem epochTokens_nonpass (v : NetView) (h : v.tokens.head?≠some .pass) :
    v.epochTokens.getLast?≠some .pass := by
  unfold NetView.epochTokens
  rw [List.getLast?_append,List.getLast?_reverse]
  cases he : (aExceptionBits v.size v.size.log2).getLast? with
  | none => simpa [he] using h
  | some t =>
    simpa [he] using aExceptionBits_nonpass v.size v.size.log2

theorem epochTokens_nil (v : NetView) (h : v.epochTokens=[]) : v.tokens=[] := by
  simp [NetView.epochTokens] at h
  exact h.1

theorem rootViewReset_endSafe {r v : RecoveryView} {ts : List ExtendedToken}
    (h : RootEndSafe r) (hs : rootViewReset r=some (v,ts)) : RecoveryEndSafe v ts := by
  cases r with
  | stable q r =>
    cases q <;> simp [RootEndSafe] at h
    simp [rootViewReset] at hs
    obtain ⟨rfl,rfl⟩ := hs
    exact ⟨epochTokens_nonpass r h.2,by simp [RecoveryView.isE]⟩
  | dormant r =>
    simp [RootEndSafe] at h
    by_cases hf : r.d.demand<r.tailNet.size
    · simp [rootViewReset,hf] at hs
      obtain ⟨rfl,rfl⟩ := hs
      refine ⟨epochTokens_nonpass r.localNet h.1,?_⟩
      intro hz
      have he := h.2 (epochTokens_nil _ hz)
      simp [RecoveryView.isE,DormantView.frontier,he]
    · simp [rootViewReset,hf] at hs

theorem rootViewClose_endSafe {s v : RecoveryView}
    (h : rootViewClose s=some v) : RootEndSafe v := by
  cases s with
  | stable q s =>
    cases q <;> simp [rootViewClose] at h
    all_goals subst v
    · simp [RootEndSafe,initialDormant]
    · simp [RootEndSafe,NetView.push]
    · simp [RootEndSafe,NetView.push]; split <;> decide
  | dormant s =>
    simp [rootViewClose] at h
    subst v
    simp [RootEndSafe,NetView.push]
    split <;> decide

private theorem nonpass_tail {t : ExtendedToken} {ts : List ExtendedToken}
    (h : (t::ts).getLast?≠some .pass) : ts.getLast?≠some .pass := by
  intro he
  exact h (by simp [List.getLast?_cons,he])

private theorem nonpass_replace {t : ExtendedToken} {ts us : List ExtendedToken}
    (h : (t::ts).getLast?≠some .pass) :
    (us++(.second::ts)).getLast?≠some .pass := by
  cases ts with
  | nil => simp
  | cons u ts =>
    have H := nonpass_tail h
    simpa [List.getLast?_append,List.getLast?_cons] using H

theorem recoveryViewStep_endSafe {s v : RecoveryView} {ts us : List ExtendedToken}
    (h : RecoveryEndSafe s ts) (hs : recoveryViewStep s ts=some (v,us)) :
    RecoveryEndSafe v us := by
  cases ts with
  | nil => simp [recoveryViewStep] at hs
  | cons t ts =>
    have ht := nonpass_tail h.1
    cases s with
    | stable q s =>
      cases q with
      | c0 =>
        by_cases hf : 1<s.size
        · simp [recoveryViewStep,hf] at hs
          obtain ⟨rfl,rfl⟩ := hs
          refine ⟨ht,?_⟩
          intro hz
          subst ts
          have hp : t≠.pass := by simpa using h.1
          cases t <;> simp [ExtendedToken.c0Mode,RecoveryView.isE] at hp ⊢
        · simp [recoveryViewStep,hf] at hs
      | f =>
        by_cases hf : t=.first ∧ s.size≤1
        · simp [recoveryViewStep,hf] at hs
        · simp [recoveryViewStep,hf] at hs
          obtain ⟨rfl,rfl⟩ := hs
          exact ⟨ht,by simp [RecoveryView.isE]⟩
      | e =>
        simp [recoveryViewStep] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact ⟨ht,by cases t <;> simp [eView,initialDormant,RecoveryView.isE]⟩
      | f2 =>
        cases t <;> simp [recoveryViewStep] at hs
        all_goals obtain ⟨rfl,rfl⟩ := hs
        all_goals exact ⟨ht,by simp [initialDormant,RecoveryView.isE]⟩
    | dormant s =>
      by_cases hf : t=.first ∧ s.localNet.size≤1
      · by_cases hg : s.d.demand<s.tailNet.size
        · simp [recoveryViewStep,hf,hg] at hs
          obtain ⟨rfl,rfl⟩ := hs
          exact ⟨nonpass_replace h.1,by simp⟩
        · simp [recoveryViewStep,hf,hg] at hs
      · simp [recoveryViewStep,hf] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact ⟨ht,by simp [RecoveryView.isE]⟩

theorem scalarStep_endSafe {s v : ScalarState} (h : s.endSafe)
    (hs : scalarStep s=some v) : v.endSafe := by
  cases s with
  | root r =>
    cases he : rootViewReset r with
    | none => simp [scalarStep,he] at hs
    | some p =>
      obtain ⟨u,ts⟩ := p
      simp [scalarStep,he] at hs
      subst v
      exact rootViewReset_endSafe h he
  | recovering s ts =>
    cases ts with
    | nil =>
      cases he : rootViewClose s with
      | none => simp [scalarStep,he] at hs
      | some u =>
        simp [scalarStep,he] at hs
        subst v
        exact rootViewClose_endSafe he
    | cons t ts =>
      cases he : recoveryViewStep s (t::ts) with
      | none => simp [scalarStep,he] at hs
      | some p =>
        obtain ⟨u,us⟩ := p
        simp [scalarStep,he] at hs
        subst v
        exact recoveryViewStep_endSafe h he

theorem firstScalarState_endSafe : firstScalarState.endSafe := by
  change (netView [.double] [false,true,false,false]).tokens.head? ≠ none ∧
    (netView [.double] [false,true,false,false]).tokens.head? ≠ some .pass
  exact ⟨by decide,by decide⟩

theorem scalarRun_endSafe {s v : ScalarState} {n : Nat}
    (h : s.endSafe) (hr : scalarRun n s=some v) : v.endSafe := by
  induction n generalizing s with
  | zero => simp [scalarRun] at hr; subst v; exact h
  | succ n ih =>
    cases he : scalarStep s with
    | none => simp [scalarRun,he] at hr
    | some u =>
      apply ih (scalarStep_endSafe h he)
      simpa [scalarRun,he] using hr

/-- The arithmetic orbit cannot have a stable E terminal recovery.
In particular its old E-unit closing obstruction is structurally
absent, regardless of the integer capacity. -/
theorem scalar_no_terminal_E (n : Nat) (v : NetView) :
    scalarRun n firstScalarState≠some (.recovering (.stable .e v) []) := by
  intro h
  have H := scalarRun_endSafe firstScalarState_endSafe h
  exact H.2 rfl trivial

#print axioms scalar_no_terminal_E
end H013Separator
