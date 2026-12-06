import H013ScalarObstruction

namespace H013Separator

/-- All dormant local networks have sufficient capacity for their
reflected signature rank, even without any latent-tail budget. -/
def RecoveryView.localRankBound : RecoveryView → Prop
  | .stable _ _ => True
  | .dormant v => 2^tokenRank v.localNet.tokens≤v.localNet.size

private theorem push_rank_bound (v : NetView) (t : ExtendedToken)
    (h : 2^tokenRank v.tokens≤v.size) :
    2^tokenRank (v.push t).tokens≤(v.push t).size := by
  cases t with
  | counter n =>
    simp [NetView.push,tokenRank,Nat.pow_add,Nat.mul_comm]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^n) h
  | sealed n =>
    simp [NetView.push,tokenRank,Nat.pow_add,Nat.mul_comm]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^n) h
  | pass => simpa [NetView.push,tokenRank] using h
  | first =>
    simp only [NetView.push]
    have hr : tokenRank ((if v.size%2=0 then ExtendedToken.second else .first)::v.tokens)
        =tokenRank v.tokens-1 := by split <;> rfl
    rw [hr]
    cases he : tokenRank v.tokens with
    | zero => rw [he] at h; simp at h ⊢; omega
    | succ n => rw [he,Nat.pow_succ] at h; simp; omega
  | second =>
    simp only [NetView.push]
    have hr : tokenRank ((if v.size%2=0 then ExtendedToken.second else .first)::v.tokens)
        =tokenRank v.tokens-1 := by split <;> rfl
    rw [hr]
    cases he : tokenRank v.tokens with
    | zero => rw [he] at h; simp at h ⊢; omega
    | succ n => rw [he,Nat.pow_succ] at h; simp; omega

private theorem fNext_rank_bound (v : NetView) (t : ExtendedToken)
    (h : 2^tokenRank v.tokens≤v.size) (hf : t=.first → 1<v.size) :
    2^tokenRank (v.fNext t).tokens≤(v.fNext t).size := by
  by_cases he : t=.first
  · subst t
    change 2^tokenRank ((if (v.size-1)%2=0 then ExtendedToken.second else .first)::v.tokens)≤(v.size-1+1)/2
    have hr : tokenRank ((if (v.size-1)%2=0 then ExtendedToken.second else .first)::v.tokens)
        =tokenRank v.tokens-1 := by split <;> rfl
    rw [hr]
    cases he : tokenRank v.tokens with
    | zero => have H := hf rfl; simp; omega
    | succ n => rw [he,Nat.pow_succ] at h; simp; omega
  · simpa [NetView.fNext,he] using push_rank_bound v t h

theorem recoveryViewStep_localRankBound {s v : RecoveryView} {ts us : List ExtendedToken}
    (h : s.localRankBound) (hs : recoveryViewStep s ts=some (v,us)) :
    v.localRankBound := by
  cases ts with
  | nil => simp [recoveryViewStep] at hs
  | cons t ts =>
    cases s with
    | stable q s =>
      cases q with
      | c0 =>
        by_cases hf : 1<s.size
        · simp [recoveryViewStep,hf] at hs
          obtain ⟨rfl,rfl⟩ := hs
          trivial
        · simp [recoveryViewStep,hf] at hs
      | f =>
        by_cases hf : t=.first ∧ s.size≤1
        · simp [recoveryViewStep,hf] at hs
        · simp [recoveryViewStep,hf] at hs
          obtain ⟨rfl,rfl⟩ := hs
          trivial
      | e =>
        simp [recoveryViewStep] at hs
        obtain ⟨rfl,rfl⟩ := hs
        cases t <;> simp [eView,initialDormant,RecoveryView.localRankBound,tokenRank] <;> exact Nat.two_pow_pos _
      | f2 =>
        cases t <;> simp [recoveryViewStep] at hs
        all_goals obtain ⟨rfl,rfl⟩ := hs
        all_goals simp [initialDormant,RecoveryView.localRankBound,tokenRank] <;> exact Nat.two_pow_pos _
    | dormant s =>
      by_cases hf : t=.first ∧ s.localNet.size≤1
      · by_cases hg : s.d.demand<s.tailNet.size
        · simp [recoveryViewStep,hf,hg] at hs
          obtain ⟨rfl,rfl⟩ := hs
          trivial
        · simp [recoveryViewStep,hf,hg] at hs
      · simp [recoveryViewStep,hf] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact fNext_rank_bound s.localNet t h (by
          intro ht; by_cases hn : 1<s.localNet.size
          · exact hn
          · exact False.elim (hf ⟨ht,by omega⟩))

theorem rootViewClose_localRankBound {s v : RecoveryView}
    (h : s.localRankBound) (hs : rootViewClose s=some v) : v.localRankBound := by
  cases s with
  | stable q s =>
    cases q <;> simp [rootViewClose] at hs
    all_goals subst v
    all_goals simp [RecoveryView.localRankBound,initialDormant,tokenRank]
  | dormant s =>
    simp [rootViewClose] at hs
    subst v
    exact push_rank_bound s.localNet .second h

def ScalarState.localRankBound : ScalarState → Prop
  | .root v | .recovering v _ => v.localRankBound

theorem scalarStep_localRankBound {s v : ScalarState} (h : s.localRankBound)
    (hs : scalarStep s=some v) : v.localRankBound := by
  cases s with
  | root r =>
    cases r with
    | stable q r =>
      cases q <;> simp [scalarStep,rootViewReset] at hs
      subst v
      trivial
    | dormant r =>
      by_cases hf : r.d.demand<r.tailNet.size
      · simp [scalarStep,rootViewReset,hf] at hs
        subst v
        trivial
      · simp [scalarStep,rootViewReset,hf] at hs
  | recovering s ts =>
    cases ts with
    | nil =>
      cases he : rootViewClose s with
      | none => simp [scalarStep,he] at hs
      | some u =>
        simp [scalarStep,he] at hs
        subst v
        exact rootViewClose_localRankBound h he
    | cons t ts =>
      cases he : recoveryViewStep s (t::ts) with
      | none => simp [scalarStep,he] at hs
      | some p =>
        obtain ⟨u,us⟩ := p
        simp [scalarStep,he] at hs
        subst v
        exact recoveryViewStep_localRankBound h he

theorem scalarRun_localRankBound {s v : ScalarState} {n : Nat}
    (h : s.localRankBound) (hr : scalarRun n s=some v) : v.localRankBound := by
  induction n generalizing s with
  | zero => simp [scalarRun] at hr; subst v; exact h
  | succ n ih =>
    cases he : scalarStep s with
    | none => simp [scalarRun,he] at hr
    | some u =>
      apply ih (scalarStep_localRankBound h he)
      simpa [scalarRun,he] using hr

theorem tokenRank_aBits (s n : Nat) (ts : List ExtendedToken) :
    tokenRank ((aExceptionBits s n).reverse++ts)=tokenRank ts-n := by
  induction n generalizing s ts with
  | zero => simp [aExceptionBits]
  | succ n ih =>
    simp only [aExceptionBits,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [ih]
    split <;> simp [tokenRank] <;> omega

theorem epochTokens_zero_rank (v : NetView)
    (h : 2^tokenRank v.tokens≤v.size) : tokenRank v.epochTokens.reverse=0 := by
  have hp := Nat.two_pow_pos (tokenRank v.tokens)
  have hs : 0<v.size := by omega
  have hlog := Nat.lt_log2_self (n:=v.size)
  have hle : tokenRank v.tokens≤v.size.log2 := by
    by_cases hf : tokenRank v.tokens≤v.size.log2
    · exact hf
    · have hpow : 2^(v.size.log2+1)≤2^tokenRank v.tokens := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  simp [NetView.epochTokens,List.reverse_append,tokenRank_aBits,show tokenRank v.tokens-v.size.log2=0 by omega]

/-- Every authenticated dormant root resets with a zero-rank
continuation. In particular its next completed recovery cannot be
large and odd, regardless of latent capacity and token expansion. -/
theorem reachable_dormant_reset_zero_rank (n : Nat) (v : DormantView)
    (h : scalarRun n firstScalarState=some (.root (.dormant v))) :
    tokenRank v.localNet.epochTokens.reverse=0 := by
  have H := scalarRun_localRankBound (s:=firstScalarState) (by trivial) h
  exact epochTokens_zero_rank v.localNet H

#print axioms reachable_dormant_reset_zero_rank
end H013Separator
