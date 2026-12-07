import H013CapacityThreshold

namespace H013Separator

/-- Signed radix exponent of a token: multiplication by 2^n for
ordinary/sealed counters, division by two for a doubler, identity for pass. -/
def tokenWeight : ExtendedToken → Int
  | .counter n | .sealed n => n
  | .first | .second => -1
  | .pass => 0

def wordWeight : List ExtendedToken → Int
  | [] => 0
  | t::ts => tokenWeight t+wordWeight ts

theorem wordWeight_append (ts us : List ExtendedToken) :
    wordWeight (ts++us)=wordWeight ts+wordWeight us := by
  induction ts with
  | nil => simp [wordWeight]
  | cons t ts ih => simp [wordWeight,ih,Int.add_assoc]

theorem wordWeight_reverse (ts : List ExtendedToken) : wordWeight ts.reverse=wordWeight ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.reverse_cons,wordWeight_append,wordWeight,ih,Int.add_comm]

/-- The unclipped signed exponent determined by the network topology.
This is NOT an assertion that the current numeric capacity is its nominal value. -/
def NetView.nominalExp (v : NetView) : Int := (v.width:Int)-1+wordWeight v.tokens

theorem NetView.advance_exp (v : NetView) (r : Nat) :
    (v.advance r).nominalExp=v.nominalExp := rfl

theorem NetView.push_exp (v : NetView) (t : ExtendedToken) :
    (v.push t).nominalExp=v.nominalExp+tokenWeight t := by
  cases t <;> simp only [NetView.push,NetView.nominalExp,wordWeight,tokenWeight]
  all_goals try omega
  all_goals by_cases hp : v.size%2=0 <;> simp [hp] <;> omega

theorem NetView.fNext_exp (v : NetView) (t : ExtendedToken) :
    (v.fNext t).nominalExp=v.nominalExp+tokenWeight t := by
  by_cases h : t=.first
  · simp [NetView.fNext,h,NetView.push_exp,NetView.advance_exp]
  · simp [NetView.fNext,h,NetView.push_exp]

theorem NetView.pad_exp (v : NetView) (n : Nat) :
    (v.pad n).nominalExp=v.nominalExp+(n:Int)+1 := by
  cases v with
  | mk ts s w =>
    cases ts with
    | nil => simp [NetView.pad,NetView.nominalExp,wordWeight]; omega
    | cons t ts => cases t <;> simp [NetView.pad,NetView.nominalExp,wordWeight,tokenWeight] <;> omega

def RecoveryMode.chargeOffset : RecoveryMode → Int
  | .c0 => 0
  | .e | .f2 => 1
  | .f => 2

def DormantView.activationWeight (v : DormantView) : Int :=
  tokenWeight (v.d.token v.localNet.width v.odd)

theorem DormantView.activate_exp (v : DormantView) :
    v.activate.nominalExp=v.tailNet.nominalExp+v.activationWeight := by
  simp [DormantView.activate,DormantView.activationWeight,NetView.push_exp,NetView.advance_exp]

/-- Mode-corrected charge. A dormant register keeps the signed
weight of its future activation frame and of its replay buffer. -/
def RecoveryView.charge (v : RecoveryView) (ts : List ExtendedToken) : Int :=
  match v with
  | .stable q v => v.nominalExp+wordWeight ts-q.chargeOffset
  | .dormant v =>
      v.tailNet.nominalExp+v.activationWeight+wordWeight v.localNet.tokens+
        wordWeight ts-v.frontier.chargeOffset

/-- Each charged event adds exactly two to the corrected exponent.
These events are determined by the capacity-free control. -/
def ControlView.chargeGain (v : ControlView) (t : ExtendedToken) : Nat :=
  match v,t with
  | .stable .c0,.sealed _ => 1
  | .stable .e,.counter _ | .stable .e,.sealed _ | .stable .e,.second => 1
  | .stable .f2,.sealed _ => 1
  | _,_ => 0

theorem recoveryViewStep_charge {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken} (h : recoveryViewStep v (t::ts)=some (u,us)) :
    u.charge us=v.charge (t::ts)+2*(v.control.chargeGain t : Int) := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> simp [RecoveryView.charge,RecoveryView.control,ControlView.chargeGain,
          NetView.c0Next,NetView.advance_exp,NetView.push_exp,NetView.pad_exp,
          wordWeight,tokenWeight,ExtendedToken.c0Mode,RecoveryMode.chargeOffset] <;> omega
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> simp [RecoveryView.charge,RecoveryView.control,ControlView.chargeGain,
          NetView.fNext_exp,wordWeight,tokenWeight,RecoveryMode.chargeOffset] <;> omega
    | e =>
      simp [recoveryViewStep] at h
      obtain ⟨rfl,rfl⟩ := h
      cases t <;> simp [RecoveryView.charge,RecoveryView.control,ControlView.chargeGain,
        eView,initialDormant,DormantView.activationWeight,DormantView.frontier,
        ActivationKind.token,wordWeight,tokenWeight,RecoveryMode.chargeOffset] <;> omega
    | f2 =>
      cases t <;> simp [recoveryViewStep] at h
      all_goals obtain ⟨rfl,rfl⟩ := h
      all_goals simp [RecoveryView.charge,RecoveryView.control,ControlView.chargeGain,
        initialDormant,DormantView.activationWeight,DormantView.frontier,ActivationKind.token,
        NetView.push_exp,wordWeight,tokenWeight,RecoveryMode.chargeOffset] <;> omega
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨rfl,_⟩ := hg
        simp [RecoveryView.charge,RecoveryView.control,ControlView.chargeGain,
          DormantView.activate_exp,wordWeight_append,wordWeight_reverse,wordWeight,tokenWeight]
        omega
      · simp [recoveryViewStep,hg,hf] at h
    · simp [recoveryViewStep,hg] at h
      obtain ⟨rfl,rfl⟩ := h
      have hw : (v.localNet.fNext t).width=v.localNet.width := by
        cases t <;> simp [NetView.fNext,NetView.push,NetView.advance]
      have hwt : wordWeight (v.localNet.fNext t).tokens=wordWeight v.localNet.tokens+tokenWeight t := by
        have H := v.localNet.fNext_exp t
        simp [NetView.nominalExp,hw] at H
        omega
      simp [RecoveryView.charge,RecoveryView.control,ControlView.chargeGain,
        DormantView.activationWeight,DormantView.frontier,hw,hwt,wordWeight]
      omega


/-- Count charged events without running the guarded numeric recovery. -/
def controlGain (v : ControlView) (ts : List ExtendedToken) : Nat :=
  match ts with
  | [] => 0
  | t::rest =>
    let q := controlStep v t rest
    v.chargeGain t+controlGain q.1 q.2
termination_by v.embed.workFuel ts
decreasing_by exact controlStep_fuel v t rest

theorem controlGain_nil (v : ControlView) : controlGain v []=0 := by
  rw [controlGain]

theorem controlGain_step (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    controlGain v (t::ts)=v.chargeGain t+controlGain (controlStep v t ts).1 (controlStep v t ts).2 := by
  rw [controlGain]

theorem finishRecovery_charge {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) :
    u.charge []=v.charge ts+2*(controlGain v.control ts:Int) := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    simp [controlGain_nil]
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i w ws he
      have hh := finishRecovery_charge h
      rw [controlGain_step,recoveryViewStep_control he]
      have hc := recoveryViewStep_charge he
      simp only [Int.natCast_add] 
      omega
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem wordWeight_aExceptionBits (s n : Nat) :
    wordWeight (aExceptionBits s n)=-(n:Int) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp [aExceptionBits]
    split <;> simp [wordWeight,tokenWeight,ih] <;> omega

theorem NetView.reset_charge (v : NetView) :
    (RecoveryView.stable .c0 ⟨[],2^v.width,v.width+1⟩).charge v.epochTokens=
    v.nominalExp+1-(v.size.log2:Int) := by
  simp [RecoveryView.charge,NetView.nominalExp,NetView.epochTokens,wordWeight_append,
    wordWeight_reverse,wordWeight_aExceptionBits,wordWeight,RecoveryMode.chargeOffset]
  omega

theorem rootViewClose_charge {v : RecoveryView} {r : NetView}
    (h : rootViewClose v=some (.stable .f r)) :
    r.nominalExp=v.charge []+1 := by
  cases v with
  | dormant v => simp [rootViewClose] at h
  | stable q v =>
    cases q <;> simp [rootViewClose,initialDormant] at h
    all_goals subst r
    all_goals simp [RecoveryView.charge,RecoveryMode.chargeOffset,wordWeight,NetView.push_exp,tokenWeight] <;> omega

/-- Every successful stable-to-stable epoch has this exact topological
exponent, regardless of the magnitudes of its numeric capacities. -/
theorem stableEpoch_exp {v r : NetView}
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    r.nominalExp=v.nominalExp-(v.size.log2:Int)+2+
      2*(controlGain (.stable .c0) v.epochTokens:Int) := by
  unfold scalarEpoch at h
  simp only [rootViewReset] at h
  cases he : finishRecovery (.stable .c0 ⟨[],2^v.width,v.width+1⟩) v.epochTokens with
  | none => simp [he] at h
  | some u =>
    simp [he] at h
    have hc := finishRecovery_charge he
    rw [NetView.reset_charge] at hc
    have hh := rootViewClose_charge h
    change u.charge []=v.nominalExp+1-(v.size.log2:Int)+
      2*(controlGain (.stable .c0) v.epochTokens:Int) at hc
    omega

/-- At a nominal power-of-two root, every stable successor has a
positive even signed exponent. Numeric saturation remains separate. -/
theorem stableEpoch_even_exp {v r : NetView}
    (hn : v.nominalExp=(v.size.log2:Int))
    (h : scalarEpoch (.stable .f v)=some (.stable .f r)) :
    ∃ k : Nat, 0<k ∧ r.nominalExp=2*(k:Int) := by
  refine ⟨controlGain (.stable .c0) v.epochTokens+1,by omega,?_⟩
  rw [stableEpoch_exp h,hn]
  omega

#print axioms recoveryViewStep_charge
#print axioms finishRecovery_charge
#print axioms stableEpoch_exp
#print axioms stableEpoch_even_exp
end H013Separator
