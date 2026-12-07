import H013StairEpoch
import H013StairRoute
import H013DormantRank

namespace H013Separator
open H013Dyadic

/-- A large dummy main capacity makes every single guard-free control
step realizable; the dormant local state is retained exactly. -/
def ExactControl.dummy : ExactControl → RecoveryView
  | .stable q => .stable q ⟨[],3,1⟩
  | .dormant n d odd => .dormant ⟨n,d,odd,⟨[],3,1⟩⟩

theorem ExactControl.dummy_exactControl (v : ExactControl) :
    v.dummy.exactControl=v := by cases v <;> rfl

theorem exactStep_realize (v : ExactControl) (t : ExtendedToken)
    (ts : List ExtendedToken) :
    ∃ u us, recoveryViewStep v.dummy (t::ts)=some (u,us) := by
  cases v with
  | stable q =>
    cases q <;> cases t <;> simp [ExactControl.dummy,recoveryViewStep]
  | dormant n d odd =>
    by_cases h : t=.first ∧ n.size≤1
    · cases d <;> simp [ExactControl.dummy,recoveryViewStep,h,ActivationKind.demand]
    · simp [ExactControl.dummy,recoveryViewStep,h]

def ExactControl.pendingRank (v : ExactControl) (ts : List ExtendedToken) : Nat :=
  match v with
  | .stable _ => tokenRank ts.reverse
  | .dormant n _ _ => tokenRank (ts.reverse++n.tokens)

theorem RecoveryView.pendingRank_eq (v : RecoveryView) (ts : List ExtendedToken) :
    v.exactControl.pendingRank ts=v.pendingRank ts := by cases v <;> rfl

theorem exactStep_rank (v : ExactControl) (t : ExtendedToken) (ts : List ExtendedToken) :
    (exactStep v t ts).1.pendingRank (exactStep v t ts).2≤v.pendingRank (t::ts) := by
  obtain ⟨u,us,h⟩ := exactStep_realize v t ts
  have H := recoveryViewStep_exactControl h
  rw [ExactControl.dummy_exactControl] at H
  rw [H,RecoveryView.pendingRank_eq,← ExactControl.dummy_exactControl v,RecoveryView.pendingRank_eq]
  exact recoveryViewStep_rank h

/-- Rank dominates total signed weight, with no assumption on width
or the order of the positive and negative contributions. -/
theorem wordWeight_le_tokenRank (ts : List ExtendedToken) :
    wordWeight ts≤(tokenRank ts:Int) := by
  induction ts with
  | nil => simp [wordWeight,tokenRank]
  | cons t ts ih =>
    cases t <;> simp [wordWeight,tokenRank,tokenWeight] <;> omega

/-- The non-main contribution to corrected nominal credit charge. -/
def ExactControl.extraCharge (v : ExactControl) (ts : List ExtendedToken) : Int :=
  match v with
  | .stable q => wordWeight ts-q.chargeOffset
  | .dormant n d odd =>
    tokenWeight (d.token n.width odd)+wordWeight n.tokens+wordWeight ts-
      (if odd then RecoveryMode.e else RecoveryMode.c0).chargeOffset

theorem RecoveryView.charge_eq_extra (v : RecoveryView) (ts : List ExtendedToken) :
    v.charge ts=v.mainNominal+v.exactControl.extraCharge ts := by
  cases v with
  | stable q n =>
    simp [RecoveryView.charge,RecoveryView.mainNominal,RecoveryView.exactControl,
      ExactControl.extraCharge]
    omega
  | dormant x =>
    simp [RecoveryView.charge,RecoveryView.mainNominal,RecoveryView.exactControl,
      ExactControl.extraCharge,DormantView.activationWeight,DormantView.frontier]
    omega

/-- The corrected charge identity holds on the entirely guard-free
route. No numerical credit inequality is used. -/
theorem exactStep_charge (v : ExactControl) (t : ExtendedToken) (ts : List ExtendedToken) :
    (exactStep v t ts).1.extraCharge (exactStep v t ts).2 =
      v.extraCharge (t::ts)+(needStairOne v t).slope+
        2*(v.project.chargeGain t:Int) := by
  obtain ⟨u,us,h⟩ := exactStep_realize v t ts
  have H := recoveryViewStep_exactControl h
  rw [ExactControl.dummy_exactControl] at H
  have hc := recoveryViewStep_charge h
  rw [RecoveryView.charge_eq_extra,RecoveryView.charge_eq_extra,
      ExactControl.dummy_exactControl,← RecoveryView.exactControl_project,
      ExactControl.dummy_exactControl] at hc
  have hs := needStairOne_step_slope h
  rw [ExactControl.dummy_exactControl] at hs
  rw [H]
  change u.exactControl.extraCharge us = _
  omega

theorem needStairOne_up_le_one (v : ExactControl) (t : ExtendedToken) :
    (needStairOne v t).up≤1 := by
  cases v with
  | stable q => cases q <;> cases t <;> simp [needStairOne,pushStair,Stair.addOffset,Stair.identity]
  | dormant n d odd =>
    by_cases h : t=.first ∧ n.size≤1
    · simp [needStairOne,h,Stair.addOffset]
      cases d <;> cases odd <;> simp [ActivationKind.token,pushStair]
      all_goals split <;> simp
    · simp [needStairOne,h,Stair.identity]

/-- Every dormant-to-dormant step and every birth has unchanged main
nominal exponent. -/
theorem exactStep_dormant_slope_zero (v : ExactControl) (t : ExtendedToken)
    (ts : List ExtendedToken) (n : NetView) (d : ActivationKind) (odd : Bool)
    (h : (exactStep v t ts).1=.dormant n d odd) :
    (needStairOne v t).slope=0 := by
  cases v with
  | stable q =>
    cases q <;> cases t <;>
      simp [exactStep,needStairOne,Stair.slope_identity,ExactControl.fresh] at h ⊢
  | dormant n d odd =>
    by_cases H : t=.first ∧ n.size≤1
    · simp [exactStep,H] at h
    · simp [needStairOne,H,Stair.slope_identity]

/-- The route budget is at least two. If the control is stable,
the corrected charge and zero pending rank guarantee this; if
dormant, the budget is inherited unchanged from its birth. -/
def ExactControl.jumpInvariant (v : ExactControl) (ts : List ExtendedToken)
    (w : Int) : Prop :=
  v.pendingRank ts=0 ∧ 2≤w ∧ 2≤w+v.extraCharge ts

theorem exactStep_jumpInvariant (v : ExactControl) (t : ExtendedToken)
    (ts : List ExtendedToken) (w : Int)
    (h : v.jumpInvariant (t::ts) w) :
    (exactStep v t ts).1.jumpInvariant (exactStep v t ts).2
      (w-(needStairOne v t).slope) := by
  obtain ⟨hr,hw,hc⟩ := h
  have hr' := exactStep_rank v t ts
  have he := exactStep_charge v t ts
  have hg : 0≤(v.project.chargeGain t:Int) := by omega
  have hzero : (exactStep v t ts).1.pendingRank (exactStep v t ts).2=0 := by omega
  have hcharge : 2≤w-(needStairOne v t).slope+
      (exactStep v t ts).1.extraCharge (exactStep v t ts).2 := by omega
  refine ⟨hzero,?_,hcharge⟩
  cases he' : (exactStep v t ts).1 with
  | stable q =>
    have H := wordWeight_le_tokenRank (exactStep v t ts).2.reverse
    rw [wordWeight_reverse] at H
    rw [he'] at hzero hcharge
    change tokenRank (exactStep v t ts).2.reverse=0 at hzero
    have Hq : 0≤q.chargeOffset := by cases q <;> decide
    simp [ExactControl.extraCharge] at hcharge
    rw [hzero] at H
    omega
  | dormant n d odd =>
    rw [exactStep_dormant_slope_zero v t ts n d odd he']
    omega

/-- A zero-rank route of charge at least two always satisfies the
staircase jump test. Its numerical success has NOT been assumed. -/
theorem exactStairTrace_fits (v : ExactControl) (ts : List ExtendedToken)
    (w : Int) (h : v.jumpInvariant ts w) :
    Stair.routeFits w (exactStairTrace v ts) := by
  cases ts with
  | nil =>
    rw [exactStairTrace,Stair.routeFits]
    exact Int.le_trans (by decide : (0:Int)≤2) h.2.1
  | cons t ts =>
    rw [exactStairTrace,Stair.routeFits]
    have hu := needStairOne_up_le_one v t
    refine ⟨by have H := h.2.1; omega,?_⟩
    exact exactStairTrace_fits _ _ _ (exactStep_jumpInvariant v t ts w h)
termination_by v.project.embed.workFuel ts
decreasing_by all_goals subst_vars; exact exactStep_fuel v t ts

theorem exactStairTrace_final_budget (v : ExactControl) (ts : List ExtendedToken)
    (w : Int) (h : v.jumpInvariant ts w) :
    2≤w-(needStair v ts).slope := by
  cases ts with
  | nil => rw [needStair,Stair.slope_identity]; have H := h.2.1; omega
  | cons t ts =>
    have H := exactStairTrace_final_budget _ _ _
      (exactStep_jumpInvariant v t ts w h)
    rw [needStair,Stair.slope_comp]
    omega
termination_by v.project.embed.workFuel ts
decreasing_by all_goals subst_vars; exact exactStep_fuel v t ts

/-- Both the recovery and its terminal close fit the initial nominal
credit exponent, for any zero-rank, sufficiently charged route. -/
theorem jumpInvariant_full_fit (v : ExactControl) (ts : List ExtendedToken)
    (w : Int) (h : v.jumpInvariant ts w) :
    (((needStair v ts).comp (controlFinish v.project ts).closeStair).up:Int)≤w := by
  rw [Stair.comp_up_le_iff,needStair_local_jump_iff]
  refine ⟨exactStairTrace_fits v ts w h,?_⟩
  have H := exactStairTrace_final_budget v ts w h
  have K : (controlFinish v.project ts).closeStair.up≤2 := by
    cases controlFinish v.project ts with
    | stable q => cases q <;> decide
    | dormant n odd => simp [ControlView.closeStair,Stair.identity]
  omega

/-- The former global jump obligation is automatic for a saturated
stable root whose rank is within its nominal exponent. -/
theorem stableEpoch_rank_jump (v : NetView)
    (he : v.nominalExp=(v.size.log2:Int))
    (hr : 2^tokenRank v.tokens≤v.size) (hw : 0<v.width) :
    v.epochStair.up≤v.width+1 := by
  have hzero := epochTokens_zero_rank v hr
  have hcharge := v.reset_charge
  rw [he] at hcharge
  have H : (ExactControl.stable .c0).jumpInvariant v.epochTokens (v.width+1:Int) := by
    refine ⟨hzero,?_,?_⟩
    · omega
    · rw [RecoveryView.charge_eq_extra] at hcharge
      simp [RecoveryView.mainNominal,RecoveryView.exactControl,NetView.nominalExp,wordWeight] at hcharge
      omega
  have J := jumpInvariant_full_fit _ _ _ H
  change (v.epochStair.up:Int)≤(v.width+1:Int) at J
  omega

#print axioms exactStep_charge
#print axioms exactStairTrace_fits
#print axioms jumpInvariant_full_fit
#print axioms stableEpoch_rank_jump

end H013Separator
