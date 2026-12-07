import H013SharpTail
import H013RankJump

namespace H013Separator
open H013Dyadic

/-- Only the main register's four operations can change its emitted
signature. All dormant-local work is handled by ExactControl. -/
inductive MainOp where
  | keep
  | advance (r : Nat)
  | push (r : Nat) (t : ExtendedToken)
  | pad (r n : Nat)
  deriving DecidableEq, Repr

def MainOp.apply (op : MainOp) (v : NetView) : NetView :=
  match op with
  | .keep => v
  | .advance r => v.advance r
  | .push r t => (v.advance r).push t
  | .pad r n => (v.advance r).pad n

def ExactControl.mainOp (v : ExactControl) (t : ExtendedToken) : MainOp :=
  match v with
  | .stable .c0 =>
    match t with
    | .first => .advance 1
    | .counter _ | .second => .push 1 t
    | .sealed n => .pad 1 (n+1)
    | .pass => .pad 1 0
  | .stable .f => .push (if t=.first then 1 else 0) t
  | .stable .e => .keep
  | .stable .f2 =>
    match t with
    | .counter n => .push 0 (.sealed (n+1))
    | .first => .push 0 .pass
    | .second => .push 0 (.sealed 0)
    | _ => .keep
  | .dormant n d odd =>
    if t=.first ∧ n.size≤1 then .push d.demand (d.token n.width odd) else .keep

def RecoveryView.mainNet : RecoveryView → NetView
  | .stable _ n => n
  | .dormant d => d.tailNet

theorem RecoveryView.mainNet_credit (v : RecoveryView) :
    v.mainNet.credit=v.mainCredit := by cases v <;> rfl

theorem recoveryViewStep_mainOp {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us)) :
    u.mainNet=(v.exactControl.mainOp t).apply v.mainNet := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        cases t <;> rfl
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [recoveryViewStep,hg] at h
        obtain ⟨rfl,rfl⟩ := h
        by_cases ht : t=.first
        · simp [RecoveryView.mainNet,RecoveryView.exactControl,ExactControl.mainOp,MainOp.apply,NetView.fNext,ht]
        · simp [RecoveryView.mainNet,RecoveryView.exactControl,ExactControl.mainOp,MainOp.apply,NetView.fNext,ht,NetView.advance]
    | e =>
      simp [recoveryViewStep] at h
      obtain ⟨rfl,rfl⟩ := h
      cases t <;> rfl
    | f2 =>
      cases t <;> simp [recoveryViewStep] at h <;> obtain ⟨rfl,rfl⟩ := h
      all_goals simp [RecoveryView.mainNet,RecoveryView.exactControl,ExactControl.mainOp,MainOp.apply,NetView.advance,initialDormant]
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [recoveryViewStep,hg,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [RecoveryView.mainNet,RecoveryView.exactControl,ExactControl.mainOp,MainOp.apply,hg,DormantView.activate]
      · simp [recoveryViewStep,hg,hf] at h
    · simp [recoveryViewStep,hg] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [RecoveryView.mainNet,RecoveryView.exactControl,ExactControl.mainOp,MainOp.apply,hg]

/-- At every successful step with positive output credit, the
right-adjoint shadow arithmetic is not merely a bound: it is exact. -/
theorem recoveryViewStep_credit_exact {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us)) (hu : 0<u.mainCredit) :
    (u.mainCredit:Int)=(needStairOne v.exactControl t).maxInput v.mainCredit := by
  have H (b : Nat) (hb : 0<b) :
      b≤u.mainCredit ↔ (b:Int)≤(needStairOne v.exactControl t).maxInput v.mainCredit := by
    rw [← Stair.eval_le_iff,needStairOne_eval _ _ _ hb,Int.ofNat_le,← exactNeedOne_iff v t ts hb]
    constructor
    · intro he
      exact ⟨u,us,h,he⟩
    · rintro ⟨w,ws,he,hb'⟩
      rw [h] at he
      obtain ⟨rfl,rfl⟩ := Option.some.inj he |> Prod.mk.inj
      exact hb'
  have hl := (H _ hu).1 (Nat.le_refl _)
  have hh := (H (u.mainCredit+1) (by omega)).2
  omega

/-- The output signature is carried independently of the actual
large nominal power-of-two credit. Width is relative to the original
bottom width, so this object is independent of the width as well. -/
structure OutputShadow where
  tokens : List ExtendedToken
  growth : Nat
  error : Int
  deriving DecidableEq, Repr

def OutputShadow.pushToken (v : OutputShadow) (r : Nat) (t : ExtendedToken) :
    List ExtendedToken :=
  match t with
  | .first | .second =>
    (if ((v.error+1)/2-(r:Int))%2=0 then .second else .first)::v.tokens
  | _ => t::v.tokens

def OutputShadow.padToken (v : OutputShadow) (n : Nat) : List ExtendedToken :=
  match v.tokens with
  | [] => []
  | .counter k::ts => .counter (n+1+k)::ts
  | .sealed k::ts => .sealed (n+1+k)::ts
  | .first::ts | .second::ts => .counter n::ts
  | .pass::ts => .sealed (n+1)::ts

def MainOp.output (op : MainOp) (v : OutputShadow) : OutputShadow :=
  match op with
  | .keep | .advance _ => v
  | .push r t => {v with tokens:=v.pushToken r t}
  | .pad _ n =>
    ⟨v.padToken n,v.growth+(if v.tokens.isEmpty then n+1 else 0),v.error⟩

def OutputShadow.matches (v : OutputShadow) (u : NetView) (b w : Nat) : Prop :=
  u.tokens=v.tokens ∧ u.width=b+v.growth ∧ (u.credit:Int)=2^w+v.error

theorem OutputShadow.size_parity {v : OutputShadow} {u : NetView} {b w : Nat}
    (h : v.matches u b w) (hw : 2≤w) (r : Nat) (hr : r≤u.size) :
    ((u.advance r).size%2=0) ↔ ((v.error+1)/2-(r:Int))%2=0 := by
  obtain ⟨_,_,hc⟩ := h
  have hsize := u.credit_size
  have hcast : ((u.credit:Int)+1)/2=u.size := by exact_mod_cast hsize
  have hw' : ∃ k : Nat, w=k+2 := ⟨w-2,by omega⟩
  obtain ⟨k,rfl⟩ := hw'
  rw [hc,Int.pow_succ,Int.pow_succ] at hcast
  have hsum : (2^k*2*2+(v.error+1))/2=(2:Int)^k*2+(v.error+1)/2 := by
    rw [show (2:Int)^k*2*2+(v.error+1)=(v.error+1)+2*((2:Int)^k*2) by omega]
    omega
  have hsize' : (u.size:Int)=2^k*2+(v.error+1)/2 := by omega
  have ha : ((u.advance r).size:Int)=(u.size:Int)-r := by
    simp [NetView.advance,Int.ofNat_sub hr]
  have hpar : (((u.advance r).size:Int)%2=0) ↔ ((v.error+1)/2-(r:Int))%2=0 := by
    rw [ha,hsize']
    omega
  exact_mod_cast hpar

theorem MainOp.output_shape (op : MainOp) (v : OutputShadow) (u : NetView) (b w : Nat)
    (h : v.matches u b w) (hw : 2≤w)
    (hr : ∀ r t, op=.push r t → r≤u.size) :
    (op.apply u).tokens=(op.output v).tokens ∧
      (op.apply u).width=b+(op.output v).growth := by
  have ht := h.1
  have hb := h.2.1
  cases op with
  | keep => exact ⟨ht,hb⟩
  | advance r => exact ⟨ht,hb⟩
  | push r t =>
    have hp := v.size_parity h hw r (hr r t rfl)
    change (u.size-r)%2=0 ↔ _ at hp
    cases t <;> simp [MainOp.apply,MainOp.output,OutputShadow.pushToken,NetView.push,NetView.advance,ht,hb,hp]
  | pad r n =>
    cases hv : v.tokens with
    | nil =>
      simp [MainOp.apply,MainOp.output,OutputShadow.padToken,NetView.advance,NetView.pad,ht,hv,hb,Nat.add_assoc]
    | cons t ts =>
      cases t <;> simp [MainOp.apply,MainOp.output,OutputShadow.padToken,NetView.advance,NetView.pad,ht,hv,hb]

theorem recoveryViewStep_push_guard {v u : RecoveryView} {t : ExtendedToken}
    {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us))
    (r : Nat) (a : ExtendedToken) (hr : v.exactControl.mainOp t=.push r a) :
    r≤v.mainNet.size := by
  cases v with
  | stable q v =>
    cases q with
    | c0 =>
      by_cases hg : 1<v.size
      · cases t <;> simp [RecoveryView.exactControl,ExactControl.mainOp] at hr <;> simp [RecoveryView.mainNet] <;> omega
      · simp [recoveryViewStep,hg] at h
    | f =>
      by_cases hg : t=.first ∧ v.size≤1
      · simp [recoveryViewStep,hg] at h
      · simp [RecoveryView.exactControl,ExactControl.mainOp] at hr
        by_cases ht : t=.first <;> simp_all [RecoveryView.mainNet] <;> omega
    | e => simp [RecoveryView.exactControl,ExactControl.mainOp] at hr
    | f2 =>
      cases t <;> simp [RecoveryView.exactControl,ExactControl.mainOp] at hr <;> simp_all [RecoveryView.mainNet] <;> omega
  | dormant v =>
    by_cases hg : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size
      · simp [RecoveryView.exactControl,ExactControl.mainOp,hg] at hr
        simp [RecoveryView.mainNet]
        omega
      · simp [recoveryViewStep,hg,hf] at h
    · simp [RecoveryView.exactControl,ExactControl.mainOp,hg] at hr

def outputStep (v : ExactControl) (t : ExtendedToken) (a : OutputShadow) : OutputShadow :=
  { (v.mainOp t).output a with error:=(needStairOne v t).maxInput a.error }

/-- Exact correspondence for one step. The only required exponent
conditions are those already guaranteed by zero rank and charge. -/
theorem outputStep_matches {v u : RecoveryView} {t : ExtendedToken} {ts us : List ExtendedToken}
    (h : recoveryViewStep v (t::ts)=some (u,us)) (hu : 0<u.mainCredit)
    (a : OutputShadow) (b w : Nat) (ha : a.matches v.mainNet b w) (hw : 2≤w) :
    (outputStep v.exactControl t a).matches u.mainNet b
      (w-(needStairOne v.exactControl t).up+(needStairOne v.exactControl t).down) := by
  have H := recoveryViewStep_mainOp h
  have K := MainOp.output_shape (v.exactControl.mainOp t) a v.mainNet b w ha hw
    (recoveryViewStep_push_guard h)
  have hfit : (needStairOne v.exactControl t).up≤w := by
    have H := needStairOne_up_le_one v.exactControl t
    omega
  have hc := recoveryViewStep_credit_exact h hu
  rw [← v.mainNet_credit,ha.2.2,Stair.maxInput_pow_add _ _ hfit] at hc
  exact ⟨by simpa [outputStep,H] using K.1,by simpa [outputStep,H] using K.2,
    by simp [outputStep,RecoveryView.mainNet_credit,hc,Int.add_comm]⟩

#print axioms recoveryViewStep_credit_exact
#print axioms outputStep_matches

/-- Guard-free transducer emitting the full main token word, its
bottom-width growth, and signed error. No large nominal power is
evaluated. -/
def outputFinish (v : ExactControl) (ts : List ExtendedToken) (a : OutputShadow) :
    ExactControl × OutputShadow :=
  match ts with
  | [] => (v,a)
  | t::rest =>
    let p := exactStep v t rest
    outputFinish p.1 p.2 (outputStep v t a)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t rest

theorem outputFinish_nil (v : ExactControl) (a : OutputShadow) :
    outputFinish v [] a=(v,a) := by rw [outputFinish]

theorem outputFinish_step (v : ExactControl) (t : ExtendedToken)
    (ts : List ExtendedToken) (a : OutputShadow) :
    outputFinish v (t::ts) a=
      outputFinish (exactStep v t ts).1 (exactStep v t ts).2 (outputStep v t a) := by
  rw [outputFinish]

theorem outputFinish_shadow (v : ExactControl) (ts : List ExtendedToken) (a : OutputShadow) :
    ((outputFinish v ts a).1,(outputFinish v ts a).2.error)=shadowFinish v ts a.error := by
  cases ts with
  | nil => rw [outputFinish_nil,shadowFinish_nil]
  | cons t ts =>
    rw [outputFinish_step,shadowFinish_step,outputFinish_shadow]
    rfl
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem outputFinish_matches {v u : RecoveryView} {ts : List ExtendedToken}
    (h : finishRecovery v ts=some u) (hv : 0<v.mainCredit)
    (a : OutputShadow) (b w : Nat) (ha : a.matches v.mainNet b w)
    (hj : v.exactControl.jumpInvariant ts w) :
    let p := outputFinish v.exactControl ts a
    p.1=u.exactControl ∧ ∃ w' : Nat, 2≤w' ∧ p.2.matches u.mainNet b w' := by
  cases ts with
  | nil =>
    rw [finishRecovery_nil] at h
    cases h
    rw [outputFinish_nil]
    exact ⟨rfl,w,by have H := hj.2.1; omega,ha⟩
  | cons t ts =>
    rw [finishRecovery] at h
    split at h
    · contradiction
    · rename_i z zs he
      have hp := recoveryViewStep_positive hv he
      have hc := recoveryViewStep_exactControl he
      let f := needStairOne v.exactControl t
      let w1 := w-f.up+f.down
      have hw : 2≤w := by have H := hj.2.1; omega
      have hf : f.up≤w := by have H := needStairOne_up_le_one v.exactControl t; dsimp [f]; omega
      have heq : (w1:Int)=(w:Int)-f.slope := by
        dsimp [w1,Stair.slope]
        rw [Int.ofNat_sub hf]
        omega
      have hm := outputStep_matches he hp a b w ha hw
      have hj' := exactStep_jumpInvariant v.exactControl t ts w hj
      rw [hc,← heq] at hj'
      rw [outputFinish_step,hc]
      exact outputFinish_matches h hp (outputStep v.exactControl t a) b w1 hm hj'
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

/-- Closing is itself a shape-only operation at a positive nominal
credit exponent of at least two. The last field records the exact
signed output SIZE error, not the pre-close credit error. -/
def outputClose (v : ExactControl) (a : OutputShadow) : Option OutputShadow :=
  match v with
  | .stable .f =>
    some { (MainOp.push 0 .second).output a with error:=v.project.closeStair.maxInput a.error }
  | .stable .f2 =>
    some { (MainOp.push 0 (.sealed 0)).output a with error:=v.project.closeStair.maxInput a.error }
  | _ => none

theorem outputClose_matches {u : RecoveryView} {r : NetView}
    (h : rootViewClose u=some (.stable .f r))
    (a : OutputShadow) (b w : Nat) (ha : a.matches u.mainNet b w)
    (hw : 2≤w) :
    ∃ z, outputClose u.exactControl a=some z ∧
      r.tokens=z.tokens ∧ r.width=b+z.growth := by
  cases u with
  | dormant v => simp [rootViewClose] at h
  | stable q v =>
    cases q with
    | c0 => simp [rootViewClose] at h
    | e => simp [rootViewClose,initialDormant] at h
    | f =>
      simp [rootViewClose] at h
      subst r
      let op := MainOp.push 0 .second
      let z := {op.output a with error:=(ControlView.stable .f).closeStair.maxInput a.error}
      have H := MainOp.output_shape op a v b w ha hw (by intro r t h; simp [op] at h; omega)
      refine ⟨z,rfl,?_,?_⟩
      · simpa [op,MainOp.apply,NetView.advance,z] using H.1
      · simpa [op,MainOp.apply,NetView.advance,z] using H.2
    | f2 =>
      simp [rootViewClose] at h
      subst r
      let op := MainOp.push 0 (.sealed 0)
      let z := {op.output a with error:=(ControlView.stable .f2).closeStair.maxInput a.error}
      have H := MainOp.output_shape op a v b w ha hw (by intro r t h; simp [op] at h; omega)
      refine ⟨z,rfl,?_,?_⟩
      · simpa [op,MainOp.apply,NetView.advance,z] using H.1
      · simpa [op,MainOp.apply,NetView.advance,z] using H.2

theorem outputClose_zero_iff (v : ExactControl) (a : OutputShadow) :
    (∃ z, outputClose v a=some z ∧ z.error=0) ↔
      v.project.isStableSafe ∧ v.project.closeStair.maxInput a.error=0 := by
  cases v with
  | stable q => cases q <;> simp [outputClose,ExactControl.project,ControlView.isStableSafe]
  | dormant n d o => simp [outputClose,ExactControl.project,ControlView.isStableSafe]

/-- Word-only epoch for arbitrary exact input signature and number
of appended binary phases. Its input has no capacity or bottom width. -/
def wordEpoch (ts : List ExtendedToken) (e : Nat) : Option OutputShadow :=
  let p := outputFinish (.stable .c0) (ts.reverse++aExceptionBits 0 e) ⟨[],0,0⟩
  outputClose p.1 p.2

theorem aExceptionBits_pow_zero (n : Nat) :
    aExceptionBits (2^n) n=aExceptionBits 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ]
    simp [aExceptionBits,ih]

theorem saturatedRanked_epochTokens {v : NetView} (hv : v.saturatedRanked) :
    v.epochTokens=v.tokens.reverse++aExceptionBits 0 v.size.log2 := by
  obtain ⟨e,hs,hn,hr,hw⟩ := hv
  unfold NetView.epochTokens
  rw [hs,Nat.log2_two_pow,aExceptionBits_pow_zero]

/-- The two remaining safety obligations are exactly one word-only
output test. This is equivalent, not a sufficient overapproximation. -/
theorem wordEpoch_zero_iff {v : NetView} (hv : v.saturatedRanked) :
    (∃ z, wordEpoch v.tokens v.size.log2=some z ∧ z.error=0) ↔
      shadowOK (.stable .c0) v.epochTokens 0 := by
  unfold wordEpoch shadowOK
  rw [saturatedRanked_epochTokens hv]
  rw [← outputFinish_shadow (.stable .c0) (v.tokens.reverse++aExceptionBits 0 v.size.log2) ⟨[],0,0⟩]
  exact outputClose_zero_iff _ _

/-- On every saturated ranked root with a zero-error word epoch,
the source machine takes a successful stable saturated epoch whose
complete output signature and bottom width are given by the
width-independent word transducer. -/
theorem stableEpoch_word {v : NetView} (hv : v.saturatedRanked)
    {z : OutputShadow} (hz : wordEpoch v.tokens v.size.log2=some z)
    (hzero : z.error=0) :
    ∃ r, scalarEpoch (.stable .f v)=some (.stable .f r) ∧ r.saturatedRanked ∧
      r.tokens=z.tokens ∧ r.width=v.width+1+z.growth := by
  have H := (wordEpoch_zero_iff hv).1 ⟨z,hz,hzero⟩
  obtain ⟨hsafe,herr⟩ := (shadowOK_epoch v).1 H
  obtain ⟨r,hr,hrank⟩ := stableEpoch_rank_saturated hv hsafe herr
  refine ⟨r,hr,hrank,?_⟩
  let w : RecoveryView := .stable .c0 ⟨[],2^v.width,v.width+1⟩
  change (finishRecovery w v.epochTokens).bind rootViewClose=some (.stable .f r) at hr
  cases he : finishRecovery w v.epochTokens with
  | none => simp [he] at hr
  | some u =>
    have hc : rootViewClose u=some (.stable .f r) := by simpa [he] using hr
    have hw : w.mainCredit=2^(v.width+1) := by
      simp [w,RecoveryView.mainCredit,NetView.credit,NetView.headDebt,Nat.pow_succ,Nat.mul_comm]
    have hpos : 0<w.mainCredit := by rw [hw]; exact Nat.two_pow_pos _
    have ha : (⟨[],0,0⟩:OutputShadow).matches w.mainNet (v.width+1) (v.width+1) := by
      simp [OutputShadow.matches,w,RecoveryView.mainNet,NetView.credit,NetView.headDebt,Int.pow_succ,Int.mul_comm]
    obtain ⟨e,hs,hn,hrk,hwidth⟩ := hv
    have hlog : v.nominalExp=(v.size.log2:Int) := by rw [hs,Nat.log2_two_pow,hn]
    have hR : 2^tokenRank v.tokens≤v.size := by
      rw [hs]
      apply Nat.pow_le_pow_right (by decide)
      unfold NetView.nominalRankBound at hrk
      omega
    have hj : w.exactControl.jumpInvariant v.epochTokens (v.width+1:Int) := by
      have hcharge := v.reset_charge
      rw [hlog] at hcharge
      refine ⟨epochTokens_zero_rank v hR,by omega,?_⟩
      rw [RecoveryView.charge_eq_extra] at hcharge
      simp [RecoveryView.mainNominal,RecoveryView.exactControl,NetView.nominalExp,wordWeight] at hcharge
      change 2≤(v.width+1:Int)+(ExactControl.stable .c0).extraCharge v.epochTokens
      omega
    obtain ⟨hmode,k,hk,hm⟩ := outputFinish_matches he hpos ⟨[],0,0⟩ _ _ ha hj
    obtain ⟨z',hz',ht,hw'⟩ := outputClose_matches hc _ _ _ hm hk
    rw [← hmode] at hz'
    change outputClose (outputFinish (.stable .c0) v.epochTokens ⟨[],0,0⟩).1
      (outputFinish (.stable .c0) v.epochTokens ⟨[],0,0⟩).2=some z' at hz'
    have htok := saturatedRanked_epochTokens (show v.saturatedRanked from ⟨e,hs,hn,hrk,hwidth⟩)
    rw [htok] at hz'
    change wordEpoch v.tokens v.size.log2=some z' at hz'
    rw [hz] at hz'
    cases hz'
    exact ⟨ht,hw'⟩

#print axioms outputFinish_matches
#print axioms wordEpoch_zero_iff
#print axioms stableEpoch_word

end H013Separator
