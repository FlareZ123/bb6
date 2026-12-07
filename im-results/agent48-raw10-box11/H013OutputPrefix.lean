import H013Band
namespace H013Separator
open H013Dyadic

private theorem local_first (v : NetView) (h : 1<v.size) :
    v.fNext .first=
      ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
        v.size/2,v.width⟩ := by
  simp only [NetView.fNext,if_pos rfl,NetView.advance,NetView.push]
  by_cases he : v.size%2=0
  · have ho : ¬ (v.size-1)%2=0 := by omega
    simp [he,ho]
    omega
  · have ho : (v.size-1)%2=0 := by omega
    simp [he,ho]
    omega

private theorem local_second (v : NetView) :
    v.fNext .second=
      ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩ := by
  simp only [NetView.fNext,show ExtendedToken.second≠.first from by decide,
    if_false,NetView.push]
  by_cases he : v.size%2=0
  · have ho : ¬ (v.size+1)%2=0 := by omega
    simp [he,ho]
  · have ho : (v.size+1)%2=0 := by omega
    simp [he,ho]

def activateShadow (v : NetView) (d : ActivationKind) (odd : Bool) (a : OutputShadow) : OutputShadow :=
  { (MainOp.push d.demand (d.token v.width odd)).output a with
    error := (dormantActivationStair v d odd).maxInput a.error }

/-- Exact dormant carry macro for the entire emitted word, not just
the control and signed deficit. -/
theorem outputFinish_dormant_add (v : NetView) (d : ActivationKind) (odd : Bool)
    (s n : Nat) (hv : 0<v.size) (h : v.size+s<2^n) (a : OutputShadow) :
    outputFinish (.dormant v d odd) (aExceptionBits s n) a =
      outputFinish (.stable (if odd then .e else .c0))
        (v.tokens.reverse++aExceptionBits (v.size+s) n)
        (activateShadow v d odd a) := by
  induction n generalizing v s with
  | zero => simp at h; omega
  | succ n ih =>
    have hp : v.size+s<2^n*2 := by simpa [Nat.pow_succ] using h
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · simp only [if_pos he]
      rw [outputFinish_step]
      by_cases hg : v.size≤1
      · have hv' : v.size=1 := by omega
        have hpar : ¬ (v.size+s)%2=0 := by omega
        have hd : (v.size+s)/2=s/2 := by omega
        simp [exactStep,outputStep,ExactControl.mainOp,MainOp.output,needStairOne,dormantActivationStair,activateShadow,hg,hpar,hd]
      · have hfit : 1<v.size := by omega
        simp only [exactStep,outputStep,ExactControl.mainOp,MainOp.output,needStairOne,true_and,hg,if_false,local_first v hfit,
          Stair.maxInput_identity]
        have hpos : 0<v.size/2 := by omega
        have hbound : v.size/2+s/2<2^n := by omega
        let u : NetView := ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
          v.size/2,v.width⟩
        change outputFinish (.dormant u d odd) (aExceptionBits (s/2) n) a=_
        rw [ih u (s/2) hpos hbound]
        have hpar : (v.size+s)%2=v.size%2 := by omega
        have hd : (v.size+s)/2=v.size/2+s/2 := by omega
        simp [u,hpar,hd,List.reverse_cons,List.append_assoc,dormantActivationStair,activateShadow]
    · simp only [if_neg he]
      rw [outputFinish_step]
      simp only [exactStep,outputStep,ExactControl.mainOp,MainOp.output,needStairOne,show ¬ (ExtendedToken.second=ExtendedToken.first ∧ v.size≤1) from by simp,if_false,local_second,
        Stair.maxInput_identity]
      have hpos : 0<(v.size+1)/2 := by omega
      have hbound : (v.size+1)/2+s/2<2^n := by omega
      let u : NetView := ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩
      change outputFinish (.dormant u d odd) (aExceptionBits (s/2) n) a=_
      rw [ih u (s/2) hpos hbound]
      have hpar : (v.size+s)%2=(v.size+1)%2 := by omega
      have hd : (v.size+s)/2=(v.size+1)/2+s/2 := by omega
      simp [u,hpar,hd,List.reverse_cons,List.append_assoc,dormantActivationStair,activateShadow]

#print axioms outputFinish_dormant_add

/-- The emitted output prefix is computable without the binary
suffix or its length. Mode and carry are the same prefix summary
as before; the new result additionally retains all output tokens. -/
def prefixOutput (q : RecoveryMode) (ts : List ExtendedToken) (a : OutputShadow) : OutputShadow :=
  let b := (outputFinish (.stable q) ts a).2
  match h : (shadowFinish (.stable q) ts 0).1 with
  | .stable _ => b
  | .dormant v d odd =>
    prefixOutput (if odd then .e else .c0) v.tokens.reverse (activateShadow v d odd b)
termination_by ts.length
decreasing_by
  have H := shadowFinish_dormant_measure q ts v d odd 0 h
  simpa using H.1

theorem prefixOutput_stable {q : RecoveryMode} {ts : List ExtendedToken} {r : RecoveryMode}
    (a : OutputShadow) (h : (shadowFinish (.stable q) ts 0).1=.stable r) :
    prefixOutput q ts a=(outputFinish (.stable q) ts a).2 := by
  rw [prefixOutput]; split <;> simp_all

theorem prefixOutput_dormant {q : RecoveryMode} {ts : List ExtendedToken}
    {v : NetView} {d : ActivationKind} {odd : Bool}
    (a : OutputShadow) (h : (shadowFinish (.stable q) ts 0).1=.dormant v d odd) :
    prefixOutput q ts a=
      prefixOutput (if odd then .e else .c0) v.tokens.reverse
        (activateShadow v d odd (outputFinish (.stable q) ts a).2) := by
  rw [prefixOutput]; split <;> simp_all

theorem outputFinish_control_independent (q : RecoveryMode) (ts : List ExtendedToken)
    (a : OutputShadow) :
    (outputFinish (.stable q) ts a).1=(shadowFinish (.stable q) ts 0).1 := by
  have h := congrArg Prod.fst (outputFinish_shadow (.stable q) ts a)
  exact h.trans (shadowFinish_control_independent _ _ _ _)

/-- Full mixed-prefix normalization theorem: the next output word,
not just its signed error, is exactly given by the normalized prefix
and the incremented binary suffix. -/
theorem prefixOutput_exact (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (a : OutputShadow) (h : s+(prefixSummary q ts).carry<2^n) :
    outputFinish (.stable q) (ts++aExceptionBits s n) a =
      outputFinish (.stable (prefixSummary q ts).mode)
        (aExceptionBits (s+(prefixSummary q ts).carry) n)
        (prefixOutput q ts a) := by
  rw [outputFinish_append,outputFinish_control_independent]
  cases he : (shadowFinish (.stable q) ts 0).1 with
  | stable r => simp [prefixSummary_stable he,prefixOutput_stable a he]
  | dormant v d odd =>
    simp only [prefixSummary_dormant he,prefixOutput_dormant a he] at h ⊢
    have H := shadowFinish_dormant_measure q ts v d odd 0 he
    rw [outputFinish_dormant_add v d odd s n H.2.2.1 (by omega)]
    rw [prefixOutput_exact (if odd then .e else .c0) v.tokens.reverse (v.size+s) n _
      (by omega)]
    congr 2 <;> omega
termination_by ts.length
decreasing_by
  have H := shadowFinish_dormant_measure q ts v d odd 0 he
  simpa using H.1

#print axioms prefixOutput_exact

/-- The arithmetic and output summaries agree even without a
fitting suffix or any actual execution hypothesis. -/
theorem prefixOutput_error (q : RecoveryMode) (ts : List ExtendedToken)
    (a : OutputShadow) :
    (prefixOutput q ts a).error=(prefixSummary q ts).stair.maxInput a.error := by
  have H := congrArg Prod.snd (outputFinish_shadow (.stable q) ts a)
  change (outputFinish (.stable q) ts a).2.error=(shadowFinish (.stable q) ts a.error).2 at H
  rw [shadowFinish_value] at H
  cases he : (shadowFinish (.stable q) ts 0).1 with
  | stable r => rw [prefixOutput_stable a he,prefixSummary_stable he]; exact H
  | dormant v d odd =>
    rw [prefixOutput_dormant a he,prefixSummary_dormant he,prefixOutput_error]
    dsimp [activateShadow]
    rw [H,Stair.maxInput_comp,Stair.maxInput_comp]
termination_by ts.length
decreasing_by
  have H := shadowFinish_dormant_measure q ts v d odd 0 he
  simpa using H.1

theorem outputFinish_e_carry (s n : Nat) (h : s/2+1<2^n) (a : OutputShadow) :
    outputFinish (.stable .e) (aExceptionBits s (n+1)) a =
      outputFinish (.stable (if s%2=0 then .e else .c0))
        (aExceptionBits (s/2+1) n)
        (activateShadow ⟨[],1,1⟩ .bare (s%2=0) a) := by
  simp only [aExceptionBits]
  by_cases he : s%2=0
  · simp only [if_pos he,decide_true]
    rw [outputFinish_step]
    simp only [exactStep,outputStep,ExactControl.mainOp,MainOp.output,needStairOne,Stair.maxInput_identity]
    change outputFinish (.dormant ⟨[],1,1⟩ .bare true)
      (aExceptionBits (s/2) n) a=_
    rw [outputFinish_dormant_add _ _ _ _ _ (by decide) (by simpa [Nat.add_comm] using h)]
    simp [Nat.add_comm,he]
  · simp only [if_neg he,decide_false]
    rw [outputFinish_step]
    simp only [exactStep,outputStep,ExactControl.mainOp,MainOp.output,needStairOne,Stair.maxInput_identity]
    change outputFinish (.dormant ⟨[],1,1⟩ .bare false)
      (aExceptionBits (s/2) n) a=_
    rw [outputFinish_dormant_add _ _ _ _ _ (by decide) (by simpa [Nat.add_comm] using h)]
    simp [Nat.add_comm,he]

/-- Every mixed prefix normalizing to F gives an explicit quotient
and emitted binary word, with no iteration through the suffix. -/
theorem prefixOutput_close_f (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (a : OutputShadow) (hf : s+(prefixSummary q ts).carry<2^n)
    (hm : (prefixSummary q ts).mode=.f) :
    let p:=outputFinish (.stable q) (ts++aExceptionBits s n) a
    let b:=prefixOutput q ts a
    let Z:=b.signedSize+(s+(prefixSummary q ts).carry:Nat)+2^n
    outputClose p.1 p.2=some ⟨(signedBits Z (n+1)).reverse++b.tokens,b.growth,Z/2^(n+1)⟩ := by
  rw [prefixOutput_exact q ts s n a hf,hm]
  exact outputFinish_close_f_binary _ _ _ hf

#print axioms prefixOutput_error
#print axioms outputFinish_e_carry
#print axioms prefixOutput_close_f

end H013Separator
