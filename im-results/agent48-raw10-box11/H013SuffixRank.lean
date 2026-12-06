import H013EndSafe

namespace H013Separator

/-- Maximum nonnegative suffix weight in chronological order, stored
outermost first. Counter/sealed width contributes +n, doubler -1,
pass 0. This is the reflected walk (Lindley recurrence). -/
def tokenRank : List ExtendedToken → Nat
  | [] => 0
  | .counter n::ts => tokenRank ts+n
  | .sealed n::ts => tokenRank ts+n
  | .first::ts | .second::ts => tokenRank ts-1
  | .pass::ts => tokenRank ts

theorem tokenRank_append_mono (as bs cs : List ExtendedToken)
    (h : tokenRank bs≤tokenRank cs) :
    tokenRank (as++bs)≤tokenRank (as++cs) := by
  induction as with
  | nil => exact h
  | cons a as ih => cases a <;> simp only [List.cons_append,tokenRank] <;> omega

theorem tokenRank_append_eq (as bs cs : List ExtendedToken)
    (h : tokenRank bs=tokenRank cs) :
    tokenRank (as++bs)=tokenRank (as++cs) := by
  exact Nat.le_antisymm (tokenRank_append_mono as bs cs (by omega))
    (tokenRank_append_mono as cs bs (by omega))

theorem tokenRank_drop (t : ExtendedToken) (ts : List ExtendedToken) :
    tokenRank ts.reverse≤tokenRank (t::ts).reverse := by
  rw [List.reverse_cons]
  simpa using tokenRank_append_mono ts.reverse [] [t] (Nat.zero_le _)

def RecoveryView.pendingRank (v : RecoveryView) (ts : List ExtendedToken) : Nat :=
  match v with
  | .stable _ _ => tokenRank ts.reverse
  | .dormant x => tokenRank (ts.reverse++x.localNet.tokens)

def RecoveryView.oddRanked (v : RecoveryView) : Prop :=
  match v with
  | .dormant x => x.odd=true → x.localNet.size=2^tokenRank x.localNet.tokens
  | _ => True

private theorem push_rank (v : NetView) (t : ExtendedToken) :
    tokenRank (v.push t).tokens=tokenRank (t::v.tokens) := by
  cases t <;> simp [NetView.push,tokenRank]
  all_goals split <;> rfl

private theorem fNext_rank (v : NetView) (t : ExtendedToken) :
    tokenRank (v.fNext t).tokens=tokenRank (t::v.tokens) := by
  by_cases h : t=.first
  · subst t
    simp [NetView.fNext,push_rank,NetView.advance]
  · simp [NetView.fNext,h,push_rank]

private theorem fNext_dyadic (v : NetView) (t : ExtendedToken)
    (h : v.size=2^tokenRank v.tokens) (hf : t=.first → 1<v.size) :
    (v.fNext t).size=2^tokenRank (v.fNext t).tokens := by
  rw [fNext_rank]
  cases t with
  | counter n =>
    simp [NetView.fNext,NetView.push,tokenRank,h,Nat.pow_add,Nat.mul_comm]
  | sealed n =>
    simp [NetView.fNext,NetView.push,tokenRank,h,Nat.pow_add,Nat.mul_comm]
  | pass => simp [NetView.fNext,NetView.push,tokenRank,h]
  | first =>
    simp only [NetView.fNext,if_pos rfl,NetView.push,NetView.advance,tokenRank,h]
    cases he : tokenRank v.tokens with
    | zero => have H := hf rfl; simp [h,he] at H
    | succ n => have hp := Nat.two_pow_pos n; simp [Nat.pow_succ]; omega
  | second =>
    simp only [NetView.fNext,show ExtendedToken.second≠.first from by decide,
      if_false,NetView.push,tokenRank,h]
    cases he : tokenRank v.tokens with
    | zero => simp
    | succ n => simp [Nat.pow_succ]; omega

/-- Every recovery step can only lower the pending suffix-rank. A
dormant local restore moves a token from pending into the local
signature, and activation moves the signature back unchanged in
weight, replacing a first by a second. -/
theorem recoveryViewStep_rank {s v : RecoveryView} {ts us : List ExtendedToken}
    (hs : recoveryViewStep s ts=some (v,us)) :
    v.pendingRank us≤s.pendingRank ts := by
  cases ts with
  | nil => simp [recoveryViewStep] at hs
  | cons t ts =>
    have hdrop := tokenRank_drop t ts
    cases s with
    | stable q s =>
      cases q with
      | c0 =>
        by_cases hf : 1<s.size
        · simp [recoveryViewStep,hf] at hs
          obtain ⟨rfl,rfl⟩ := hs
          cases t <;> exact hdrop
        · simp [recoveryViewStep,hf] at hs
      | f =>
        by_cases hf : t=.first ∧ s.size≤1
        · simp [recoveryViewStep,hf] at hs
        · simp [recoveryViewStep,hf] at hs
          obtain ⟨rfl,rfl⟩ := hs
          exact hdrop
      | e =>
        simp [recoveryViewStep] at hs
        obtain ⟨rfl,rfl⟩ := hs
        cases t <;> simpa [eView,initialDormant,RecoveryView.pendingRank] using hdrop
      | f2 =>
        cases t <;> simp [recoveryViewStep] at hs
        all_goals obtain ⟨rfl,rfl⟩ := hs
        all_goals simpa [initialDormant,RecoveryView.pendingRank] using hdrop
    | dormant s =>
      by_cases hf : t=.first ∧ s.localNet.size≤1
      · by_cases hg : s.d.demand<s.tailNet.size
        · simp [recoveryViewStep,hf,hg] at hs
          obtain ⟨rfl,rfl⟩ := hs
          obtain ⟨rfl,_⟩ := hf
          simp [RecoveryView.pendingRank,List.reverse_append,List.reverse_cons,List.append_assoc,tokenRank]
          exact Nat.le_of_eq (tokenRank_append_eq _ _ _ rfl)
        · simp [recoveryViewStep,hf,hg] at hs
      · simp [recoveryViewStep,hf] at hs
        obtain ⟨rfl,rfl⟩ := hs
        simp only [RecoveryView.pendingRank,List.reverse_cons,List.append_assoc,List.singleton_append]
        exact Nat.le_of_eq (tokenRank_append_eq _ _ _ (fNext_rank s.localNet t))

/-- Odd dormant registers are born with one local service unit. Their
local capacity remains precisely the exponential of the reflected walk
of their own signature. -/
theorem recoveryViewStep_oddRanked {s v : RecoveryView} {ts us : List ExtendedToken}
    (h : s.oddRanked) (hs : recoveryViewStep s ts=some (v,us)) : v.oddRanked := by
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
        cases t <;> simp [eView,initialDormant,RecoveryView.oddRanked,tokenRank]
      | f2 =>
        cases t <;> simp [recoveryViewStep] at hs
        all_goals obtain ⟨rfl,rfl⟩ := hs
        all_goals simp [initialDormant,RecoveryView.oddRanked,tokenRank]
    | dormant s =>
      by_cases hf : t=.first ∧ s.localNet.size≤1
      · by_cases hg : s.d.demand<s.tailNet.size
        · simp [recoveryViewStep,hf,hg] at hs
          obtain ⟨rfl,rfl⟩ := hs
          trivial
        · simp [recoveryViewStep,hf,hg] at hs
      · simp [recoveryViewStep,hf] at hs
        obtain ⟨rfl,rfl⟩ := hs
        intro he
        exact fNext_dyadic s.localNet t (h he) (by intro ht; by_cases hn : 1<s.localNet.size; exact hn; exact False.elim (hf ⟨ht,by omega⟩))

inductive RecoveryViewReach : RecoveryView → List ExtendedToken →
    RecoveryView → List ExtendedToken → Prop where
  | refl (s : RecoveryView) (ts : List ExtendedToken) : RecoveryViewReach s ts s ts
  | step {s v w ts us ws} : RecoveryViewReach s ts v us →
      recoveryViewStep v us=some (w,ws) → RecoveryViewReach s ts w ws

theorem RecoveryViewReach.rank {s v ts us} (h : RecoveryViewReach s ts v us) :
    v.pendingRank us≤s.pendingRank ts := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hs ih => exact Nat.le_trans (recoveryViewStep_rank hs) ih

theorem RecoveryViewReach.oddRanked {s v ts us} (h : RecoveryViewReach s ts v us)
    (hs : s.oddRanked) : v.oddRanked := by
  induction h with
  | refl => exact hs
  | step _ ht ih => exact recoveryViewStep_oddRanked ih ht

/-- A zero-rank exact reset word excludes the large odd-dormant
boundary throughout its whole recovery. This is a purely arithmetic
sufficient condition on the starting root's authentic token list. -/
theorem odd_terminal_unit_of_zero_rank {q : RecoveryMode} {net : NetView}
    {ts : List ExtendedToken} {v : DormantView}
    (h : RecoveryViewReach (.stable q net) ts (.dormant v) [])
    (hz : tokenRank ts.reverse=0) (ho : v.odd=true) :
    v.localNet.size=1 := by
  have hr := h.rank
  have hd := h.oddRanked (by trivial)
  change tokenRank v.localNet.tokens≤tokenRank ts.reverse at hr
  have hzero : tokenRank v.localNet.tokens=0 := by omega
  have he := hd ho
  simpa [hzero] using he

#print axioms recoveryViewStep_rank
#print axioms recoveryViewStep_oddRanked
#print axioms odd_terminal_unit_of_zero_rank
end H013Separator
