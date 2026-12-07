import H013BinaryMacro

namespace H013Separator

/-- Only FIRST and PASS have a one-unit padding debt. All other
outermost-frame kinds (including an empty stack) have no debt. -/
def NetView.headDebt (v : NetView) : Nat :=
  match v.tokens with
  | .first::_ | .pass::_ => 1
  | _ => 0

def NetView.credit (v : NetView) : Nat := 2*v.size-v.headDebt

theorem NetView.headDebt_le (v : NetView) : v.headDebt≤1 := by
  cases v with
  | mk ts s w =>
    cases ts with
    | nil => simp [NetView.headDebt]
    | cons t ts => cases t <;> simp [NetView.headDebt]

theorem NetView.credit_size (v : NetView) : (v.credit+1)/2=v.size := by
  have H := v.headDebt_le
  unfold NetView.credit
  omega

theorem NetView.credit_ge_size_iff (v : NetView) {a : Nat} (ha : 0<a) :
    a≤v.size ↔ 2*a-1≤v.credit := by
  have H := v.credit_size
  omega

theorem NetView.credit_advance (v : NetView) (r : Nat) :
    (v.advance r).credit=v.credit-2*r := by
  unfold NetView.credit
  have H : (v.advance r).headDebt=v.headDebt := rfl
  rw [H]
  simp [NetView.advance]
  omega

theorem NetView.credit_push (v : NetView) (t : ExtendedToken) :
    (v.push t).credit=match t with
      | .first | .second => v.size
      | .counter n | .sealed n => 2^(n+1)*v.size
      | .pass => 2*v.size-1 := by
  cases t <;> simp [NetView.push,NetView.credit,NetView.headDebt,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  all_goals by_cases hp : v.size%2=0 <;> simp [hp,NetView.headDebt] <;> omega

/-- Padding, formerly the source of a conservative one-unit loss,
is exact multiplication in credit coordinates. -/
theorem NetView.credit_pad (v : NetView) (n : Nat) :
    (v.pad n).credit=2^(n+1)*v.credit := by
  cases v with
  | mk ts s w =>
    cases ts with
    | nil => simp [NetView.pad,NetView.credit,NetView.headDebt,Nat.mul_left_comm]
    | cons t ts =>
      cases t <;> simp [NetView.pad,NetView.credit,NetView.headDebt,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- Minimal *size* before a push attaining positive credit b. -/
def pushSizeNeed (t : ExtendedToken) (b : Nat) : Nat :=
  match t with
  | .first | .second => b
  | .counter n | .sealed n => ceilPow (n+1) b
  | .pass => (b+2)/2

theorem pushSizeNeed_pos (t : ExtendedToken) {b : Nat} (hb : 0<b) :
    0<pushSizeNeed t b := by
  cases t <;> simp [pushSizeNeed] <;> first | exact ceilPow_pos _ hb | omega

theorem push_credit_iff (v : NetView) (t : ExtendedToken) {b : Nat} (hb : 0<b) :
    b≤(v.push t).credit ↔ pushSizeNeed t b≤v.size := by
  rw [NetView.credit_push]
  cases t <;> simp only [pushSizeNeed] <;> first | exact ceilPow_le_iff.symm | omega

theorem advance_push_credit_iff (v : NetView) (r : Nat) (t : ExtendedToken)
    {b : Nat} (hb : 0<b) :
    b≤((v.advance r).push t).credit ↔
      2*(r+pushSizeNeed t b)-1≤v.credit := by
  rw [push_credit_iff _ _ hb]
  have hp := pushSizeNeed_pos t hb
  rw [← NetView.credit_ge_size_iff v (show 0<r+pushSizeNeed t b by omega)]
  simp [NetView.advance]
  omega

theorem advance_push_credit_guard (v : NetView) (r : Nat) (t : ExtendedToken)
    {b : Nat} (hb : 0<b) (h : 2*(r+pushSizeNeed t b)-1≤v.credit) :
    r<v.size := by
  rw [← advance_push_credit_iff v r t hb,push_credit_iff _ _ hb] at h
  have hp := pushSizeNeed_pos t hb
  simp [NetView.advance] at h
  omega

theorem advance_credit_iff (v : NetView) (r : Nat) {b : Nat} (hb : 0<b) :
    b≤(v.advance r).credit ↔ b+2*r≤v.credit := by
  rw [NetView.credit_advance]
  omega

theorem advance_pad_credit_iff (v : NetView) (r n : Nat) {b : Nat} (hb : 0<b) :
    b≤((v.advance r).pad n).credit ↔ ceilPow (n+1) b+2*r≤v.credit := by
  rw [NetView.credit_pad,← ceilPow_le_iff,advance_credit_iff _ _ (ceilPow_pos _ hb)]

/-- The exact route retains the dormant delimiter as well as local
size, width and signature. It still ignores all stable arithmetic. -/
inductive ExactControl where
  | stable (q : RecoveryMode)
  | dormant (net : NetView) (d : ActivationKind) (odd : Bool)
  deriving DecidableEq, Repr

def RecoveryView.exactControl : RecoveryView → ExactControl
  | .stable q _ => .stable q
  | .dormant v => .dormant v.localNet v.d v.odd

def ExactControl.project : ExactControl → ControlView
  | .stable q => .stable q
  | .dormant v _ o => .dormant v o

theorem RecoveryView.exactControl_project (v : RecoveryView) :
    v.exactControl.project=v.control := by
  cases v <;> rfl

def ExactControl.fresh (d : ActivationKind) (w : Nat) (o : Bool) : ExactControl :=
  .dormant ⟨[],2^(w-1),w⟩ d o

def exactStep (v : ExactControl) (t : ExtendedToken) (ts : List ExtendedToken) :
    ExactControl × List ExtendedToken :=
  match v with
  | .stable .c0 => (.stable t.c0Mode,ts)
  | .stable .f => (.stable .f,ts)
  | .stable .e =>
    (match t with
      | .counter n => .fresh .bare (n+2) false
      | .sealed n => .fresh .one (n+1) false
      | .first => .fresh .bare 1 true
      | .second => .fresh .bare 1 false
      | .pass => .fresh .one 1 true,ts)
  | .stable .f2 =>
    (match t with
      | .sealed n => .fresh .two (n+1) false
      | .pass => .fresh .two 1 true
      | _ => .stable .f,ts)
  | .dormant net d odd =>
    if t=.first ∧ net.size≤1 then
      (.stable (if odd then .e else .c0),net.tokens.reverse++(.second::ts))
    else (.dormant (net.fNext t) d odd,ts)

theorem exactStep_project (v : ExactControl) (t : ExtendedToken) (ts : List ExtendedToken) :
    ((exactStep v t ts).1.project,(exactStep v t ts).2)=controlStep v.project t ts := by
  cases v with
  | stable q => cases q <;> cases t <;> rfl
  | dormant v d o => by_cases h : t=.first ∧ v.size≤1 <;> simp [exactStep,controlStep,ExactControl.project,h]

theorem recoveryViewStep_exactControl {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us)) :
    exactStep v.exactControl t ts=(u.exactControl,us) := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
    | e =>
      simp [recoveryViewStep] at h
      obtain ⟨rfl,rfl⟩ := h
      cases t <;> rfl
    | f2 =>
      cases t <;> simp [recoveryViewStep] at h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [RecoveryView.exactControl,exactStep,hg,DormantView.frontier]
      · simp [recoveryViewStep,hg,hf] at h
    · simp [recoveryViewStep,hg] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [RecoveryView.exactControl,exactStep,hg]

def RecoveryView.mainCredit : RecoveryView → Nat
  | .stable _ v => v.credit
  | .dormant v => v.tailNet.credit

/-- Minimal positive credit before one exact-route step, given the
required positive credit after it. -/
def exactNeedOne (v : ExactControl) (t : ExtendedToken) (b : Nat) : Nat :=
  match v with
  | .stable .c0 =>
    match t with
    | .first => b+2
    | .second | .counter _ => 2*(1+pushSizeNeed t b)-1
    | .sealed n => ceilPow (n+2) b+2
    | .pass => ceilPow 1 b+2
  | .stable .f => 2*((if t=.first then 1 else 0)+pushSizeNeed t b)-1
  | .stable .e => b
  | .stable .f2 =>
    match t with
    | .counter n => 2*pushSizeNeed (.sealed (n+1)) b-1
    | .first => 2*pushSizeNeed .pass b-1
    | .second => 2*pushSizeNeed (.sealed 0) b-1
    | _ => b
  | .dormant net d odd =>
    if t=.first ∧ net.size≤1 then
      2*(d.demand+pushSizeNeed (d.token net.width odd) b)-1
    else b

theorem exactNeedOne_pos (v : ExactControl) (t : ExtendedToken) {b : Nat}
    (hb : 0<b) : 0<exactNeedOne v t b := by
  cases v with
  | stable q =>
    cases q with
    | c0 => cases t <;> simp [exactNeedOne] <;> omega
    | f =>
      have H := pushSizeNeed_pos t hb
      simp [exactNeedOne]
      split <;> omega
    | e => exact hb
    | f2 =>
      cases t with
      | counter n =>
        have H := pushSizeNeed_pos (.sealed (n+1)) hb
        change 0<2*pushSizeNeed (.sealed (n+1)) b-1
        omega
      | first =>
        have H := pushSizeNeed_pos .pass hb
        change 0<2*pushSizeNeed .pass b-1
        omega
      | second =>
        have H := pushSizeNeed_pos (.sealed 0) hb
        change 0<2*pushSizeNeed (.sealed 0) b-1
        omega
      | sealed n => exact hb
      | pass => exact hb
  | dormant v d o =>
    by_cases h : t=.first ∧ v.size≤1
    · have H := pushSizeNeed_pos (d.token v.width o) hb
      simp [exactNeedOne,h]
      omega
    · simpa [exactNeedOne,h] using hb


theorem NetView.credit_le (v : NetView) : v.credit≤2*v.size := Nat.sub_le _ _

theorem exactNeedOne_c0_ge_three (t : ExtendedToken) {b : Nat} (hb : 0<b) :
    3≤exactNeedOne (.stable .c0) t b := by
  cases t with
  | first => simp [exactNeedOne]; omega
  | second =>
    have H := pushSizeNeed_pos .second hb
    change 3≤2*(1+pushSizeNeed .second b)-1
    omega
  | counter n =>
    have H := pushSizeNeed_pos (.counter n) hb
    change 3≤2*(1+pushSizeNeed (.counter n) b)-1
    omega
  | sealed n =>
    have H := ceilPow_pos (n+2) hb
    simp [exactNeedOne]; omega
  | pass =>
    have H := ceilPow_pos 1 hb
    simp [exactNeedOne]; omega

theorem exactNeedOne_c0_iff (v : NetView) (t : ExtendedToken) {b : Nat} (hb : 0<b) :
    b≤(v.c0Next t).credit ↔ exactNeedOne (.stable .c0) t b≤v.credit := by
  cases t with
  | first => exact advance_credit_iff v 1 hb
  | second => exact advance_push_credit_iff v 1 .second hb
  | counter n => exact advance_push_credit_iff v 1 (.counter n) hb
  | sealed n => exact advance_pad_credit_iff v 1 (n+1) hb
  | pass => exact advance_pad_credit_iff v 1 0 hb

theorem exactNeedOne_f_iff (v : NetView) (t : ExtendedToken) {b : Nat} (hb : 0<b) :
    b≤(v.fNext t).credit ↔ exactNeedOne (.stable .f) t b≤v.credit := by
  by_cases h : t=.first
  · simp only [NetView.fNext,exactNeedOne,h,ite_true]
    exact advance_push_credit_iff v 1 .first hb
  · simp only [NetView.fNext,exactNeedOne,h,ite_false]
    simpa [NetView.advance] using advance_push_credit_iff v 0 t hb

/-- Exact, necessary AND sufficient, single-step credit threshold.
Unlike the earlier capacity threshold, this loses no phase information. -/
theorem exactNeedOne_iff (v : RecoveryView) (t : ExtendedToken) (ts : List ExtendedToken)
    {b : Nat} (hb : 0<b) :
    (∃ u us, recoveryViewStep v (t::ts)=some (u,us) ∧ b≤u.mainCredit) ↔
      exactNeedOne v.exactControl t b≤v.mainCredit := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simpa [recoveryViewStep,hg,RecoveryView.exactControl,RecoveryView.mainCredit] using
          exactNeedOne_c0_iff v t hb
      · have H := exactNeedOne_c0_ge_three t hb
        have K := v.credit_le
        simp [recoveryViewStep,hg,RecoveryView.exactControl,RecoveryView.mainCredit]
        omega
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · obtain ⟨rfl,hsmall⟩ := hg
        have H := v.credit_le
        simp [recoveryViewStep,hsmall,RecoveryView.exactControl,RecoveryView.mainCredit,exactNeedOne,pushSizeNeed]
        omega
      · simpa [recoveryViewStep,hg,RecoveryView.exactControl,RecoveryView.mainCredit] using
          exactNeedOne_f_iff v t hb
    | e =>
      cases t <;> simp [recoveryViewStep,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,
        eView,initialDormant]
    | f2 =>
      cases t with
      | counter n =>
        simpa [recoveryViewStep,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,NetView.advance] using
          advance_push_credit_iff v 0 (.sealed (n+1)) hb
      | first =>
        simpa [recoveryViewStep,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,NetView.advance] using
          advance_push_credit_iff v 0 .pass hb
      | second =>
        simpa [recoveryViewStep,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,NetView.advance] using
          advance_push_credit_iff v 0 (.sealed 0) hb
      | sealed n => simp [recoveryViewStep,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,initialDormant]
      | pass => simp [recoveryViewStep,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,initialDormant]
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simpa [recoveryViewStep,hg,hf,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne,DormantView.activate] using
          advance_push_credit_iff v.tailNet v.d.demand (v.d.token v.localNet.width v.odd) hb
      · simp [recoveryViewStep,hg,hf,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne]
        have H := v.tailNet.credit_le
        have K := pushSizeNeed_pos (v.d.token v.localNet.width v.odd) hb
        omega
    · simp [recoveryViewStep,hg,RecoveryView.mainCredit,RecoveryView.exactControl,exactNeedOne]


theorem exactStep_fuel (v : ExactControl) (t : ExtendedToken) (ts : List ExtendedToken) :
    (exactStep v t ts).1.project.embed.workFuel (exactStep v t ts).2 <
      v.project.embed.workFuel (t::ts) := by
  have H := controlStep_fuel v.project t ts
  rw [← exactStep_project] at H
  exact H

/-- Exact backward credit threshold along the deterministic route,
including the delimiter of each dormant activation. -/
def exactNeed (v : ExactControl) (ts : List ExtendedToken) (b : Nat) : Nat :=
  match ts with
  | [] => b
  | t::rest =>
    let p := exactStep v t rest
    exactNeedOne v t (exactNeed p.1 p.2 b)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t rest

theorem exactNeed_nil (v : ExactControl) (b : Nat) : exactNeed v [] b=b := by
  rw [exactNeed]

theorem exactNeed_step (v : ExactControl) (t : ExtendedToken) (ts : List ExtendedToken) (b : Nat) :
    exactNeed v (t::ts) b=exactNeedOne v t
      (exactNeed (exactStep v t ts).1 (exactStep v t ts).2 b) := by
  rw [exactNeed]

theorem exactNeed_pos (v : ExactControl) (ts : List ExtendedToken) {b : Nat} (hb : 0<b) :
    0<exactNeed v ts b := by
  cases ts with
  | nil => simpa [exactNeed_nil] using hb
  | cons t ts =>
    rw [exactNeed_step]
    apply exactNeedOne_pos
    exact exactNeed_pos _ _ hb
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

/-- For every recovery, irrespective of how long or deeply replayed
the word is, attaining a positive target credit is EXACTLY equivalent
to one scalar input inequality. All numerical guards are included. -/
theorem finishRecovery_exactNeed (v : RecoveryView) (ts : List ExtendedToken)
    {b : Nat} (hb : 0<b) :
    (∃ u, finishRecovery v ts=some u ∧ b≤u.mainCredit) ↔
      exactNeed v.exactControl ts b≤v.mainCredit := by
  cases ts with
  | nil => simp [finishRecovery_nil,exactNeed_nil]
  | cons t ts =>
    let p := exactStep v.exactControl t ts
    let c := exactNeed p.1 p.2 b
    have hc : 0<c := exactNeed_pos _ _ hb
    rw [exactNeed_step,← exactNeedOne_iff v t ts hc]
    constructor
    · rintro ⟨u,hu,hb'⟩
      rw [finishRecovery] at hu
      split at hu
      · contradiction
      · rename_i w ws he
        have hrec : c≤w.mainCredit := by
          have hr := (finishRecovery_exactNeed w ws hb).1 ⟨u,hu,hb'⟩
          simpa only [c,p,recoveryViewStep_exactControl he] using hr
        exact ⟨w,ws,he,hrec⟩
    · rintro ⟨w,ws,he,hc'⟩
      have hn : exactNeed w.exactControl ws b≤w.mainCredit := by
        simpa only [c,p,recoveryViewStep_exactControl he] using hc'
      obtain ⟨u,hu,hb'⟩ := (finishRecovery_exactNeed w ws hb).2 hn
      exact ⟨u,(finishRecovery_step he).trans hu,hb'⟩
termination_by v.workFuel ts
decreasing_by all_goals exact recoveryViewStep_fuel (by subst_vars; assumption)

/-- Successful recovery with a positive ending main capacity is
equivalent to the least exact positive-credit threshold. -/
theorem finishRecovery_positive_iff (v : RecoveryView) (ts : List ExtendedToken) :
    (∃ u, finishRecovery v ts=some u ∧ 0<u.mainCapacity) ↔
      exactNeed v.exactControl ts 1≤v.mainCredit := by
  rw [← finishRecovery_exactNeed v ts (by decide : 0<1)]
  have he (u : RecoveryView) : 0<u.mainCapacity ↔ 1≤u.mainCredit := by
    cases u with
    | stable q v =>
      exact v.credit_ge_size_iff (by decide : 0<1)
    | dormant v =>
      exact v.tailNet.credit_ge_size_iff (by decide : 0<1)
  simp only [he]

#print axioms finishRecovery_exactNeed
#print axioms finishRecovery_positive_iff

#print axioms exactNeedOne_iff

#print axioms NetView.credit_pad
#print axioms advance_push_credit_iff
end H013Separator
