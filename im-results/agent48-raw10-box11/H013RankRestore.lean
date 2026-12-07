import H013RankJump

namespace H013Separator
open H013Dyadic

/-- This is a purely topological bound on the reflected rank of
the restored main network, independent of its numeric capacity. -/
def NetView.nominalRankBound (v : NetView) : Prop :=
  (tokenRank v.tokens:Int)≤v.nominalExp

theorem NetView.advance_rankBound (v : NetView) (r : Nat)
    (h : v.nominalRankBound) : (v.advance r).nominalRankBound := h

theorem NetView.push_rankBound (v : NetView) (t : ExtendedToken)
    (h : v.nominalRankBound) (hn : 0≤(v.push t).nominalExp) :
    (v.push t).nominalRankBound := by
  rw [NetView.push_exp] at hn
  unfold NetView.nominalRankBound at h ⊢
  rw [NetView.push_exp]
  cases t <;> simp [NetView.push,tokenRank,tokenWeight] at *
  all_goals try omega
  all_goals split <;> simp [tokenRank] <;> omega

theorem NetView.pad_rankBound (v : NetView) (n : Nat)
    (h : v.nominalRankBound) : (v.pad n).nominalRankBound := by
  unfold NetView.nominalRankBound at h ⊢
  rw [NetView.pad_exp]
  cases v with
  | mk ts s w =>
    cases ts with
    | nil => simp [NetView.pad,tokenRank] at *; omega
    | cons t ts =>
      cases t <;> simp [NetView.pad,tokenRank] at * <;> omega

theorem NetView.fNext_rankBound (v : NetView) (t : ExtendedToken)
    (h : v.nominalRankBound) (hn : 0≤(v.fNext t).nominalExp) :
    (v.fNext t).nominalRankBound := by
  by_cases ht : t=.first
  · simp only [NetView.fNext,ht,ite_true] at hn ⊢
    exact NetView.push_rankBound _ _ (v.advance_rankBound _ h) hn
  · simp only [NetView.fNext,ht,ite_false] at hn ⊢
    exact NetView.push_rankBound _ _ h hn

def RecoveryView.mainRankBound : RecoveryView → Prop
  | .stable _ v => v.nominalRankBound
  | .dormant v => v.tailNet.nominalRankBound

theorem recoveryViewStep_mainRankBound {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken} (hs : recoveryViewStep v (t::ts)=some (u,us))
    (hr : v.mainRankBound) (hn : 0≤u.mainNominal) :
    u.mainRankBound := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at hs
        obtain ⟨rfl,rfl⟩ := hs
        change v.nominalRankBound at hr
        cases t <;> simp [RecoveryView.mainRankBound,RecoveryView.mainNominal,
          NetView.c0Next] at hn ⊢
        · exact NetView.push_rankBound _ _ (v.advance_rankBound _ hr) hn
        · exact NetView.pad_rankBound _ _ (v.advance_rankBound _ hr)
        · exact v.advance_rankBound _ hr
        · exact NetView.push_rankBound _ _ (v.advance_rankBound _ hr) hn
        · exact NetView.pad_rankBound _ _ (v.advance_rankBound _ hr)
      · simp [recoveryViewStep,hg] at hs
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at hs
      · simp [recoveryViewStep,hg] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact NetView.fNext_rankBound _ _ hr hn
    | e =>
      simp [recoveryViewStep] at hs
      obtain ⟨rfl,rfl⟩ := hs
      cases t <;> exact hr
    | f2 =>
      cases t <;> simp [recoveryViewStep] at hs
      all_goals obtain ⟨rfl,rfl⟩ := hs
      all_goals first | exact NetView.push_rankBound _ _ hr hn | exact hr
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact NetView.push_rankBound _ _ (v.tailNet.advance_rankBound _ hr) hn
      · simp [recoveryViewStep,hg,hf] at hs
    · simp [recoveryViewStep,hg] at hs
      obtain ⟨rfl,rfl⟩ := hs
      exact hr

/-- On an actual successful path the formal credit exponent is
one plus the main network's nominal exponent. Thus the abstract
rank/charge invariant yields positive nominal exponents at every step. -/
theorem recoveryViewStep_jumpInvariant {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken} (hs : recoveryViewStep v (t::ts)=some (u,us))
    (h : v.exactControl.jumpInvariant (t::ts) (v.mainNominal+1)) :
    u.exactControl.jumpInvariant us (u.mainNominal+1) := by
  have H := exactStep_jumpInvariant v.exactControl t ts _ h
  rw [recoveryViewStep_exactControl hs] at H
  have K := needStairOne_step_slope hs
  have he : v.mainNominal+1-(needStairOne v.exactControl t).slope=u.mainNominal+1 := by omega
  rw [he] at H
  exact H

theorem finishRecovery_rankBound {v u : RecoveryView} {ts : List ExtendedToken}
    (hs : finishRecovery v ts=some u)
    (hr : v.mainRankBound)
    (hj : v.exactControl.jumpInvariant ts (v.mainNominal+1)) :
    u.mainRankBound ∧ u.exactControl.jumpInvariant [] (u.mainNominal+1) := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at hs
    cases hs
    exact ⟨hr,hj⟩
  | cons t ts =>
    rw [finishRecovery] at hs
    split at hs
    · contradiction
    · rename_i w ws he
      have hj' := recoveryViewStep_jumpInvariant he hj
      have hn : 0≤w.mainNominal := by have H := hj'.2.1; omega
      exact finishRecovery_rankBound hs (recoveryViewStep_mainRankBound he hr hn) hj'
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem rootViewClose_rankBound {u : RecoveryView} {r : NetView}
    (hs : rootViewClose u=some (.stable .f r))
    (hr : u.mainRankBound) (hn : 1≤u.mainNominal) :
    r.nominalRankBound := by
  cases u with
  | dormant v => simp [rootViewClose] at hs
  | stable q v =>
    cases q with
    | c0 => simp [rootViewClose] at hs
    | e => simp [rootViewClose,initialDormant] at hs
    | f =>
      simp [rootViewClose] at hs
      subst r
      apply NetView.push_rankBound _ _ hr
      rw [NetView.push_exp]
      change 1≤v.nominalExp at hn
      simp [tokenWeight]; omega
    | f2 =>
      simp [rootViewClose] at hs
      subst r
      apply NetView.push_rankBound _ _ hr
      rw [NetView.push_exp]
      change 1≤v.nominalExp at hn
      simp [tokenWeight]; omega

theorem stableEpoch_initial_jumpInvariant (v : NetView)
    (he : v.nominalExp=(v.size.log2:Int))
    (hr : 2^tokenRank v.tokens≤v.size) (hw : 0<v.width) :
    let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
    w.exactControl.jumpInvariant v.epochTokens (w.mainNominal+1) := by
  have hzero := epochTokens_zero_rank v hr
  have hc := v.reset_charge
  rw [he] at hc
  dsimp only
  have H : (RecoveryView.stable .c0 ⟨[],2^v.width,v.width+1⟩).mainNominal+1 = (v.width:Int)+1 := by
    simp [RecoveryView.mainNominal,NetView.nominalExp,wordWeight]
  rw [H]
  change (ExactControl.stable .c0).jumpInvariant v.epochTokens ((v.width:Int)+1)
  refine ⟨hzero,by omega,?_⟩
  rw [RecoveryView.charge_eq_extra] at hc
  simp [RecoveryView.mainNominal,RecoveryView.exactControl,NetView.nominalExp,wordWeight] at hc
  omega

/-- Any successful stable-to-stable epoch from a rank-compatible
nominal root again has rank within its signed nominal exponent.
This does not require the successor to be saturated. -/
theorem stableEpoch_nominalRankBound {v r : NetView}
    (hs : scalarEpoch (.stable .f v)=some (.stable .f r))
    (he : v.nominalExp=(v.size.log2:Int))
    (hr : 2^tokenRank v.tokens≤v.size) (hw : 0<v.width) :
    r.nominalRankBound := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  have hj : w.exactControl.jumpInvariant v.epochTokens (w.mainNominal+1) :=
    stableEpoch_initial_jumpInvariant v he hr hw
  have hb : w.mainRankBound := by
    change (tokenRank []:Int)≤((v.width+1:Nat):Int)-1+wordWeight []
    simp [tokenRank,wordWeight]
  change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at hs
  cases he' : finishRecovery w v.epochTokens with
  | none => simp [he'] at hs
  | some u =>
    have hclose : rootViewClose u=some (.stable .f r) := by simpa [he'] using hs
    obtain ⟨hr',hj'⟩ := finishRecovery_rankBound he' hb hj
    exact rootViewClose_rankBound hclose hr' (by have H := hj'.2.1; omega)

#print axioms finishRecovery_rankBound
#print axioms stableEpoch_nominalRankBound

end H013Separator
