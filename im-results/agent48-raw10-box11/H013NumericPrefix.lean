import H013PrefixTail
import H013NumericTail

namespace H013Separator
open H013Dyadic

/-- On a successful recovery the shadow route retains exactly the
actual mode, dormant signature and delimiter. -/
theorem finishRecovery_exact_control {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) (y : Int) :
    (shadowFinish v.exactControl ts y).1=u.exactControl := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    rw [shadowFinish_nil]
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      rw [shadowFinish_step,recoveryViewStep_exactControl he]
      exact finishRecovery_exact_control h _
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

/-- Successful numeric normalization removes all dormant prefix
activations and emits the prefix of the actual next root word. -/
structure NumericPrefix where
  mode : RecoveryMode
  net : NetView
  carry : Nat
  deriving Repr

private theorem numericPrefix_decrease {q : RecoveryMode} {net : NetView}
    {ts : List ExtendedToken} {d : DormantView}
    (h : finishRecovery (.stable q net) ts=some (.dormant d)) :
    d.localNet.tokens.reverse.length<ts.length := by
  have H := finishRecovery_control h
  change controlFinish (.stable q) ts=.dormant d.localNet d.odd at H
  have J := controlFinish_stable_dormant_bound q ts d.localNet d.odd H
  simpa using J.1

def numericPrefix (q : RecoveryMode) (net : NetView)
    (ts : List ExtendedToken) : Option NumericPrefix :=
  match h : finishRecovery (.stable q net) ts with
  | none => none
  | some (.stable r u) => some ⟨r,u,0⟩
  | some (.dormant d) =>
    if d.d.demand<d.tailNet.size then
      (numericPrefix d.frontier d.activate d.localNet.tokens.reverse).map
        (fun p => {p with carry:=d.localNet.size+p.carry})
    else none
termination_by ts.length
decreasing_by exact numericPrefix_decrease h

theorem numericPrefix_of_none {q : RecoveryMode} {net : NetView} {ts : List ExtendedToken}
    (h : finishRecovery (.stable q net) ts=none) :
    numericPrefix q net ts=none := by
  rw [numericPrefix,h]

theorem numericPrefix_of_stable {q r : RecoveryMode} {net u : NetView}
    {ts : List ExtendedToken}
    (h : finishRecovery (.stable q net) ts=some (.stable r u)) :
    numericPrefix q net ts=some ⟨r,u,0⟩ := by
  rw [numericPrefix,h]

theorem numericPrefix_of_dormant {q : RecoveryMode} {net : NetView} {ts : List ExtendedToken}
    {d : DormantView}
    (h : finishRecovery (.stable q net) ts=some (.dormant d)) :
    numericPrefix q net ts=
      if d.d.demand<d.tailNet.size then
        (numericPrefix d.frontier d.activate d.localNet.tokens.reverse).map
          (fun p => {p with carry:=d.localNet.size+p.carry})
      else none := by
  rw [numericPrefix,h]

/-- Every fitting suffix has exactly the same actual output as
the normalized prefix followed by its carry-corrected suffix.
This also preserves failure: no guard failure is discarded. -/
theorem numericPrefix_exact (q : RecoveryMode) (net : NetView) (ts : List ExtendedToken)
    (s n : Nat) (h : s+(prefixSummary q ts).carry<2^n) :
    finishRecovery (.stable q net) (ts++aExceptionBits s n)=
      (numericPrefix q net ts).bind
        (fun p => finishRecovery (.stable p.mode p.net) (aExceptionBits (s+p.carry) n)) := by
  rw [finishRecovery_append]
  cases he : finishRecovery (.stable q net) ts with
  | none => simp [numericPrefix_of_none he]
  | some u =>
    cases u with
    | stable r v =>
      simp [numericPrefix_of_stable he]
    | dormant d =>
      have hc := finishRecovery_exact_control he 0
      change (shadowFinish (.stable q) ts 0).1=.dormant d.localNet d.d d.odd at hc
      have hm := shadowFinish_dormant_measure q ts d.localNet d.d d.odd 0 hc
      rw [prefixSummary_dormant hc] at h
      simp only [Option.bind_some,numericPrefix_of_dormant he]
      rw [finishRecovery_dormant_bits d s n hm.2.2.1 (by dsimp at h; omega)]
      by_cases hg : d.d.demand<d.tailNet.size
      · simp only [if_pos hg]
        rw [numericPrefix_exact d.frontier d.activate d.localNet.tokens.reverse (d.localNet.size+s) n]
        · cases hn : numericPrefix d.frontier d.activate d.localNet.tokens.reverse with
          | none => rfl
          | some p =>
            simp only [Option.bind_some,Option.map_some]
            rw [show d.localNet.size+s+p.carry=s+(d.localNet.size+p.carry) by omega]
        · change d.localNet.size+s+(prefixSummary (if d.odd then .e else .c0) d.localNet.tokens.reverse).carry<2^n
          dsimp at h
          omega
      · simp [hg]
termination_by ts.length
decreasing_by exact numericPrefix_decrease he

/-- The arithmetic summary and actual emitted prefix agree in carry
and stable mode whenever the numeric normalization succeeds. -/
theorem numericPrefix_agrees (q : RecoveryMode) (net : NetView) (ts : List ExtendedToken)
    (p : NumericPrefix) (h : numericPrefix q net ts=some p) :
    p.mode=(prefixSummary q ts).mode ∧ p.carry=(prefixSummary q ts).carry := by
  cases he : finishRecovery (.stable q net) ts with
  | none => simp [numericPrefix_of_none he] at h
  | some u =>
    cases u with
    | stable r v =>
      have hc := finishRecovery_exact_control he 0
      change (shadowFinish (.stable q) ts 0).1=.stable r at hc
      rw [numericPrefix_of_stable he] at h
      cases h
      simp [prefixSummary_stable hc]
    | dormant d =>
      have hc := finishRecovery_exact_control he 0
      change (shadowFinish (.stable q) ts 0).1=.dormant d.localNet d.d d.odd at hc
      rw [numericPrefix_of_dormant he] at h
      split at h
      · cases hn : numericPrefix d.frontier d.activate d.localNet.tokens.reverse with
        | none => simp [hn] at h
        | some a =>
          have ha := numericPrefix_agrees d.frontier d.activate d.localNet.tokens.reverse a hn
          simp only [hn,Option.map_some,Option.some.injEq] at h
          subst p
          rw [prefixSummary_dormant hc]
          exact ⟨ha.1,by change d.localNet.size+a.carry=d.localNet.size+(prefixSummary d.frontier d.localNet.tokens.reverse).carry; rw [← ha.2]⟩
      · contradiction
termination_by ts.length
decreasing_by exact numericPrefix_decrease he

#print axioms finishRecovery_exact_control
#print axioms numericPrefix_exact
#print axioms numericPrefix_agrees
end H013Separator
