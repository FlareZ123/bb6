import H013RankRestore

namespace H013Separator
open H013Dyadic

def RecoveryView.mainWidth : RecoveryView → Nat
  | .stable _ v => v.width
  | .dormant v => v.tailNet.width

theorem NetView.push_width (v : NetView) (t : ExtendedToken) :
    (v.push t).width=v.width := by cases t <;> rfl

theorem NetView.pad_width (v : NetView) (n : Nat) :
    v.width≤(v.pad n).width := by
  cases v with
  | mk ts s w =>
    cases ts with
    | nil => simp [NetView.pad]; omega
    | cons t ts => cases t <;> simp [NetView.pad]

theorem recoveryViewStep_mainWidth {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken} (hs : recoveryViewStep v (t::ts)=some (u,us)) :
    v.mainWidth≤u.mainWidth := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at hs
        obtain ⟨rfl,rfl⟩ := hs
        cases t <;> simp [RecoveryView.mainWidth,NetView.c0Next,NetView.push_width,NetView.advance]
        · exact NetView.pad_width (v.advance 1) _
        · exact NetView.pad_width (v.advance 1) _
      · simp [recoveryViewStep,hg] at hs
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at hs
      · simp [recoveryViewStep,hg] at hs
        obtain ⟨rfl,rfl⟩ := hs
        by_cases ht : t=.first <;> simp [RecoveryView.mainWidth,NetView.fNext,ht,NetView.push_width,NetView.advance]
    | e =>
      simp [recoveryViewStep] at hs
      obtain ⟨rfl,rfl⟩ := hs
      cases t <;> simp [RecoveryView.mainWidth,eView,initialDormant]
    | f2 =>
      cases t <;> simp [recoveryViewStep] at hs
      all_goals obtain ⟨rfl,rfl⟩ := hs
      all_goals simp [RecoveryView.mainWidth,NetView.push_width,initialDormant]
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at hs
        obtain ⟨rfl,rfl⟩ := hs
        simp [RecoveryView.mainWidth,DormantView.activate,NetView.push_width,NetView.advance]
      · simp [recoveryViewStep,hg,hf] at hs
    · simp [recoveryViewStep,hg] at hs
      obtain ⟨rfl,rfl⟩ := hs
      simp [RecoveryView.mainWidth]

theorem finishRecovery_mainWidth {v u : RecoveryView} {ts : List ExtendedToken}
    (hs : finishRecovery v ts=some u) :
    v.mainWidth≤u.mainWidth := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at hs
    cases hs; exact Nat.le_refl _
  | cons t ts =>
    rw [finishRecovery] at hs
    split at hs
    · contradiction
    · rename_i w ws he
      exact Nat.le_trans (recoveryViewStep_mainWidth he) (finishRecovery_mainWidth hs)
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem stableEpoch_width {v r : NetView}
    (hs : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    v.width+1≤r.width := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at hs
  cases he : finishRecovery w v.epochTokens with
  | none => simp [he] at hs
  | some u =>
    have hclose : rootViewClose u=some (.stable .f r) := by simpa [he] using hs
    have H := finishRecovery_mainWidth he
    change v.width+1≤u.mainWidth at H
    cases u with
    | dormant v => simp [rootViewClose] at hclose
    | stable q v =>
      cases q with
      | c0 => simp [rootViewClose] at hclose
      | e => simp [rootViewClose,initialDormant] at hclose
      | f =>
        simp [rootViewClose] at hclose
        subst r
        simpa [RecoveryView.mainWidth,NetView.push_width] using H
      | f2 =>
        simp [rootViewClose] at hclose
        subst r
        simpa [RecoveryView.mainWidth,NetView.push_width] using H

/-- Stable-root induction class. The only remaining epoch tests are
terminal control and the signed zero error. Rank, dyadic scale and
positive growing width are all propagated automatically. -/
def NetView.saturatedRanked (v : NetView) : Prop :=
  ∃ e : Nat, v.size=2^e ∧ v.nominalExp=(e:Int) ∧ v.nominalRankBound ∧ 0<v.width

theorem NetView.saturatedRanked_logRank {v : NetView}
    (h : v.saturatedRanked) :
    v.nominalExp=(v.size.log2:Int) ∧ 2^tokenRank v.tokens≤v.size ∧ 0<v.width := by
  obtain ⟨e,hs,hn,hr,hw⟩ := h
  have H : tokenRank v.tokens≤e := by unfold NetView.nominalRankBound at hr; omega
  refine ⟨?_,?_,hw⟩
  · rw [hs,Nat.log2_two_pow,hn]
  · rw [hs]
    exact Nat.pow_le_pow_right (by decide) H

/-- The class is closed under the two unresolved tests, without a
separate global jump test or a separate next-root rank test. -/
theorem stableEpoch_rank_saturated {v : NetView}
    (h : v.saturatedRanked)
    (hs : (controlFinish (.stable .c0) v.epochTokens).isStableSafe)
    (hz : v.epochStair.maxInput 0=0) :
    ∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧ r.saturatedRanked := by
  obtain ⟨he,hr,hw⟩ := NetView.saturatedRanked_logRank h
  have hf := stableEpoch_rank_jump v he hr hw
  obtain ⟨r,hstep,hsize,hnom⟩ :=
    stableEpoch_stair_saturated v hs hf ((Stair.maxInput_zero_iff _).1 hz).1
  refine ⟨r,hstep,_,hsize,hnom,stableEpoch_nominalRankBound hstep he hr hw,?_⟩
  have H := stableEpoch_width hstep
  omega

#print axioms stableEpoch_width
#print axioms stableEpoch_rank_saturated

end H013Separator
