import H013NeedStair

namespace H013Separator
open H013Dyadic

/-- The signed nominal exponent of the main (rather than dormant local)
register. The exact threshold accounts only for this register. -/
def RecoveryView.mainNominal : RecoveryView → Int
  | .stable _ v => v.nominalExp
  | .dormant v => v.tailNet.nominalExp

theorem pushStair_slope (t : ExtendedToken) :
    (pushStair t).slope= -tokenWeight t := by
  cases t <;> simp [pushStair,Stair.slope,tokenWeight] <;> omega

theorem Stair.addOffset_slope (f : H013Dyadic.Stair) (r : Int) :
    (f.addOffset r).slope=f.slope := rfl

theorem needStairOne_step_slope {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken} (h : recoveryViewStep v (t::ts)=some (u,us)) :
    (needStairOne v.exactControl t).slope+u.mainNominal=v.mainNominal := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> simp [needStairOne,RecoveryView.exactControl,RecoveryView.mainNominal,
          NetView.c0Next,NetView.advance_exp,NetView.push_exp,NetView.pad_exp,
          Stair.addOffset,pushStair,Stair.slope,tokenWeight] <;> omega
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [needStairOne,RecoveryView.exactControl,RecoveryView.mainNominal,
          Stair.addOffset_slope,pushStair_slope,NetView.fNext_exp]
        omega
    | e =>
      simp [recoveryViewStep] at h
      obtain ⟨rfl,rfl⟩ := h
      cases t <;> simp [needStairOne,RecoveryView.exactControl,RecoveryView.mainNominal,
        eView,initialDormant,Stair.slope_identity]
    | f2 =>
      cases t <;> simp [recoveryViewStep] at h
      all_goals obtain ⟨rfl,rfl⟩ := h
      all_goals simp [needStairOne,RecoveryView.exactControl,RecoveryView.mainNominal,
        initialDormant,Stair.slope_identity,pushStair_slope,NetView.push_exp] <;> omega
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [needStairOne,RecoveryView.exactControl,RecoveryView.mainNominal,hg,
          Stair.addOffset_slope,pushStair_slope,DormantView.activate,NetView.advance_exp,NetView.push_exp]
        omega
      · simp [recoveryViewStep,hg,hf] at h
    · simp [recoveryViewStep,hg] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [needStairOne,RecoveryView.exactControl,RecoveryView.mainNominal,hg,
        Stair.slope_identity]

theorem finishRecovery_stair_slope {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) :
    (needStair v.exactControl ts).slope+u.mainNominal=v.mainNominal := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    rw [needStair,Stair.slope_identity]
    omega
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      have hh := finishRecovery_stair_slope h
      have hs := needStairOne_step_slope he
      rw [needStair,Stair.slope_comp,recoveryViewStep_exactControl he]
      change (needStairOne v.exactControl t).slope+(needStair w.exactControl ws).slope+u.mainNominal=v.mainNominal
      omega
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

/-- Exact credit at the end of a successful positive recovery,
obtained by inverting the single staircase. -/
theorem finishRecovery_credit_eq {v u : RecoveryView} {ts : List ExtendedToken}
    (hv : 0<v.mainCredit) (h : finishRecovery v ts=some u) :
    (u.mainCredit:Int)=(needStair v.exactControl ts).maxInput v.mainCredit := by
  have hp := finishRecovery_preserves_positive hv h
  have H := (recovery_credit_stair_iff v ts u.mainCredit hp).1 ⟨u,h,Nat.le_refl _⟩
  have K : ¬ (↑(u.mainCredit+1):Int)≤(needStair v.exactControl ts).maxInput v.mainCredit := by
    intro hn
    obtain ⟨w,hw,hb⟩ := (recovery_credit_stair_iff v ts (u.mainCredit+1) (by omega)).2 hn
    rw [h] at hw
    cases hw
    omega
  omega

/-- In a stable terminal mode, closing to a root of target capacity a
has exactly the following positive-credit threshold. Other modes are
not stable closures and this value is unused there. -/
def ControlView.closeStair (v : ControlView) : Stair :=
  match v with
  | .stable .f => ⟨2,0,0,-3⟩
  | .stable .f2 => ⟨1,0,0,-1⟩
  | _ => Stair.identity

def NetView.epochStair (v : NetView) : Stair :=
  (needStair (.stable .c0) v.epochTokens).comp
    ((controlFinish (.stable .c0) v.epochTokens).closeStair)

theorem rootViewClose_stair {v : RecoveryView} {r : NetView}
    (h : rootViewClose v=some (.stable .f r)) :
    (r.size:Int)=v.control.closeStair.maxInput v.mainCredit ∧
    v.control.closeStair.slope+ r.nominalExp = 1+v.mainNominal := by
  cases v with
  | dormant v => simp [rootViewClose] at h
  | stable q v =>
    cases q with
    | c0 => simp [rootViewClose] at h
    | e => simp [rootViewClose,initialDormant] at h
    | f =>
      simp [rootViewClose] at h
      subst r
      constructor
      · simp [RecoveryView.control,ControlView.closeStair,Stair.maxInput,RecoveryView.mainCredit,
          NetView.push,Int.natCast_ediv]
        have H := v.credit_size
        omega
      · simp [RecoveryView.control,ControlView.closeStair,Stair.slope,
          RecoveryView.mainNominal,NetView.push_exp,tokenWeight]
        omega
    | f2 =>
      simp [rootViewClose] at h
      subst r
      constructor
      · simp [RecoveryView.control,ControlView.closeStair,Stair.maxInput,RecoveryView.mainCredit,
          NetView.push]
        have H := v.credit_size
        omega
      · simp [RecoveryView.control,ControlView.closeStair,Stair.slope,
          RecoveryView.mainNominal,NetView.push_exp,tokenWeight]

/-- A stable-to-stable epoch has an explicit size and signed
reciprocal scale. No iteration of adjacent target tests is required. -/
theorem stableEpoch_stair_capacity {v r : NetView}
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    (r.size:Int)=v.epochStair.maxInput (2^(v.width+1)) ∧
      v.epochStair.slope+r.nominalExp=(v.width:Int)+1 := by
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  have hw : w.mainCredit=2^(v.width+1) := by
    simp [w,RecoveryView.mainCredit,NetView.credit,NetView.headDebt,Nat.pow_succ,Nat.mul_comm]
  have hp : 0<w.mainCredit := by rw [hw]; exact Nat.two_pow_pos _
  have hx : w.exactControl=.stable .c0 := rfl
  have hc : w.control=.stable .c0 := rfl
  have hn : w.mainNominal=(v.width:Int) := by
    simp [w,RecoveryView.mainNominal,NetView.nominalExp,wordWeight]
  change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at h
  cases he : finishRecovery w v.epochTokens with
  | none => simp [he] at h
  | some u =>
    have hclose : rootViewClose u=some (.stable .f r) := by simpa [he] using h
    obtain ⟨hr,hs⟩ := rootViewClose_stair hclose
    have H := finishRecovery_credit_eq hp he
    have K := finishRecovery_stair_slope he
    have hproj := finishRecovery_control he
    rw [hc] at hproj
    constructor
    · rw [NetView.epochStair,hproj,Stair.maxInput_comp,hr,H,hx,hw]
      simp [Int.natCast_pow]
    · rw [NetView.epochStair,hproj,Stair.slope_comp]
      rw [hx,hn] at K
      omega

/-- Whenever the input power spans the largest jump of the compressed
staircase, the actual root capacity is its nominal power plus a single
integer offset. This isolates a sharp arithmetic invariant to prove. -/
theorem stableEpoch_stair_offset {v r : NetView}
    (h : scalarEpoch (.stable .f v)=some (.stable .f r))
    (hf : v.epochStair.up≤v.width+1) :
    (r.size:Int)=2^(v.width+1-v.epochStair.up+v.epochStair.down)+
      v.epochStair.maxInput 0 ∧
    r.nominalExp=(v.width+1-v.epochStair.up+v.epochStair.down : Nat) := by
  obtain ⟨hr,hs⟩ := stableEpoch_stair_capacity h
  rw [Stair.maxInput_pow _ _ hf] at hr
  constructor
  · omega
  · unfold Stair.slope at hs
    omega

#print axioms finishRecovery_stair_slope
#print axioms finishRecovery_credit_eq
#print axioms stableEpoch_stair_capacity
#print axioms stableEpoch_stair_offset

theorem ControlView.closeStair_one {v : ControlView} (h : v.isStableSafe) :
    v.closeStair.eval 1=1 := by
  cases v with
  | stable q => cases q <;> simp [ControlView.isStableSafe,ControlView.closeStair,Stair.eval] at *
  | dormant v odd => simp [ControlView.isStableSafe] at h

theorem stableEpoch_stair_success_iff (v : NetView) :
    (∃ r, scalarEpoch (.stable .f v)=some (.stable .f r)) ↔
      (controlFinish (.stable .c0) v.epochTokens).isStableSafe ∧
        1≤v.epochStair.maxInput (2^(v.width+1)) := by
  rw [stableEpoch_stair_iff]
  constructor <;> rintro ⟨hsafe,h⟩ <;> refine ⟨hsafe,?_⟩
  · rw [NetView.epochStair,Stair.maxInput_comp,← Stair.eval_le_iff,
      ControlView.closeStair_one hsafe]
    exact h
  · rw [NetView.epochStair,Stair.maxInput_comp,← Stair.eval_le_iff,
      ControlView.closeStair_one hsafe] at h
    exact h

theorem epochStair_one_pos (v : NetView)
    (hs : (controlFinish (.stable .c0) v.epochTokens).isStableSafe) :
    0<v.epochStair.eval 1 := by
  rw [NetView.epochStair,Stair.eval_comp,ControlView.closeStair_one hs]
  have H := needStair_eval (.stable .c0) v.epochTokens 1 (by decide)
  rw [show (1:Int)=(1:Nat) by rfl,H]
  have hp := exactNeed_pos (.stable .c0) v.epochTokens (by decide : 0<1)
  omega

/-- Sufficient and exact zero-error conditions for a successful
saturated successor. The control route is evaluated only once; the
signed offset is independent of the starting power-of-two credit. -/
theorem stableEpoch_stair_saturated (v : NetView)
    (hs : (controlFinish (.stable .c0) v.epochTokens).isStableSafe)
    (hf : v.epochStair.up≤v.width+1)
    (hz : v.epochStair.eval 0≤0) :
    ∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧
      r.size=2^(v.width+1-v.epochStair.up+v.epochStair.down) ∧
      r.nominalExp=(v.width+1-v.epochStair.up+v.epochStair.down : Nat) := by
  have he := (Stair.maxInput_zero_iff v.epochStair).2 ⟨hz,epochStair_one_pos v hs⟩
  have H := Stair.maxInput_pow v.epochStair (v.width+1) hf
  rw [he,Int.zero_add] at H
  have hp : 0<(2:Int)^(v.width+1-v.epochStair.up+v.epochStair.down) :=
    Int.pow_pos (by decide : (0:Int)<2)
  obtain ⟨r,hr⟩ := (stableEpoch_stair_success_iff v).2 ⟨hs,by omega⟩
  obtain ⟨hsize,hn⟩ := stableEpoch_stair_offset hr hf
  rw [he,Int.add_zero] at hsize
  refine ⟨r,hr,?_,hn⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_pow]
  change (r.size:Int)=(2:Int)^(v.width+1-v.epochStair.up+v.epochStair.down)
  exact hsize

/-- If the route is affine, proving the threshold at target one is
at most its jump size is enough to prove the zero-error condition. -/
theorem stableEpoch_affine_saturated (v : NetView)
    (hs : (controlFinish (.stable .c0) v.epochTokens).isStableSafe)
    (hf : v.epochStair.up≤v.width+1)
    (hd : v.epochStair.down=0)
    (hb : v.epochStair.eval 1≤2^v.epochStair.up) :
    ∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧
      r.size=2^(v.width+1-v.epochStair.up) ∧
      r.nominalExp=(v.width+1-v.epochStair.up : Nat) := by
  have hp := epochStair_one_pos v hs
  have hz : v.epochStair.eval 0≤0 := by
    have H := (Stair.affine_zero_error_iff v.epochStair hd hp).2 hb
    exact ((Stair.maxInput_zero_iff v.epochStair).1 H).1
  simpa [hd] using stableEpoch_stair_saturated v hs hf hz

#print axioms stableEpoch_stair_success_iff
#print axioms stableEpoch_stair_saturated
#print axioms stableEpoch_affine_saturated

end H013Separator
