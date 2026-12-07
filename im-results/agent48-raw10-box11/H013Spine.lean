import H013PhaseOutput

namespace H013Separator
open H013Dyadic

/-- A chronological C0-fixed word has an exponent-free debt map. -/
def frozenDebtStep (d : Nat) : ExtendedToken → Option Nat
  | .counter n => some ((d+1)*2^n)
  | .second => if d%2=1 then some ((d+1)/2) else none
  | _ => none

def frozenDebt (d : Nat) : List ExtendedToken → Option Nat
  | [] => some d
  | t::ts => (frozenDebtStep d t).bind (fun c=>frozenDebt c ts)

theorem frozenDebt_append (d : Nat) (ts us : List ExtendedToken) :
    frozenDebt d (ts++us)=(frozenDebt d ts).bind (fun c=>frozenDebt c us) := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.cons_append,frozenDebt]
    cases h : frozenDebtStep d t <;> simp [h,ih]

theorem outputFinish_append (v : ExactControl) (ts us : List ExtendedToken) (a : OutputShadow) :
    outputFinish v (ts++us) a =
      outputFinish (outputFinish v ts a).1 us (outputFinish v ts a).2 := by
  cases ts with
  | nil => simp [outputFinish_nil]
  | cons t ts =>
    rw [List.cons_append,outputFinish_step,exactStep_append]
    simp only
    rw [outputFinish_step v t ts]
    exact outputFinish_append (exactStep v t ts).1 (exactStep v t ts).2 us _
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem outputStep_frozen (a : OutputShadow) (d c : Nat) (t : ExtendedToken)
    (hy : a.error= -2*(d:Int)) (h : frozenDebtStep d t=some c) :
    t.c0Mode=.c0 ∧ outputStep (.stable .c0) t a=⟨t::a.tokens,a.growth,-2*(c:Int)⟩ := by
  cases t with
  | counter n =>
    simp only [frozenDebtStep,Option.some.injEq] at h
    subst c
    refine ⟨rfl,?_⟩
    simp [outputStep,ExactControl.mainOp,MainOp.output,OutputShadow.pushToken,
      needStairOne,pushStair,Stair.addOffset,Stair.maxInput,hy,Int.pow_succ,Int.natCast_mul]
    rw [show (-2*(d:Int)-1)/2=-(d:Int)-1 by omega]
    rw [Int.add_mul,Int.one_mul]
    rw [show -(d:Int)-1+1=-(d:Int) by omega,Int.mul_neg,Int.mul_add]
    have he : (2:Int)^n*2*(d:Int)=2*((d:Int)*2^n) := by ac_rfl
    rw [he]
    omega
  | second =>
    by_cases ho : d%2=1
    · simp [frozenDebtStep,ho] at h
      subst c
      refine ⟨rfl,?_⟩
      have hp : ((-2*(d:Int)+1)/2-1)%2=0 := by omega
      simp [outputStep,ExactControl.mainOp,MainOp.output,OutputShadow.pushToken,
        needStairOne,pushStair,Stair.addOffset,Stair.maxInput,hy,hp]
      omega
    · simp [frozenDebtStep,ho] at h
  | first => simp [frozenDebtStep] at h
  | pass => simp [frozenDebtStep] at h
  | sealed n => simp [frozenDebtStep] at h

theorem outputFinish_frozenDebt (ts : List ExtendedToken) (a : OutputShadow) (d c : Nat)
    (hy : a.error= -2*(d:Int)) (h : frozenDebt d ts=some c) :
    outputFinish (.stable .c0) ts a=
      (.stable .c0,⟨ts.reverse++a.tokens,a.growth,-2*(c:Int)⟩) := by
  induction ts generalizing a d with
  | nil =>
    simp [frozenDebt] at h
    subst c
    simp [outputFinish_nil,← hy]
  | cons t ts ih =>
    simp only [frozenDebt] at h
    cases he : frozenDebtStep d t with
    | none => simp [he] at h
    | some e =>
      simp only [he,Option.bind_some] at h
      obtain ⟨hq,ha⟩:=outputStep_frozen a d e t hy he
      rw [outputFinish_step]
      simp only [exactStep,hq,ha]
      rw [ih _ e rfl h,List.reverse_cons,List.append_assoc]
      rfl

/-- Attach an opaque inner spine. Nonempty output stacks can never
expose or modify this spine, even through arbitrary dormant replay. -/
def OutputShadow.withSpine (a : OutputShadow) (spine : List ExtendedToken) : OutputShadow :=
  {a with tokens:=a.tokens++spine}

theorem MainOp.output_nonempty (op : MainOp) (a : OutputShadow) (h : a.tokens≠[]) :
    (op.output a).tokens≠[] := by
  cases op with
  | keep => exact h
  | advance r => exact h
  | push r t => cases t <;> simp [MainOp.output,OutputShadow.pushToken]
  | pad r n =>
    cases ht : a.tokens with
    | nil => contradiction
    | cons t ts => cases t <;> simp [MainOp.output,OutputShadow.padToken,ht]

theorem MainOp.output_spine (op : MainOp) (a : OutputShadow) (spine : List ExtendedToken)
    (h : a.tokens≠[]) :
    op.output (a.withSpine spine)=(op.output a).withSpine spine := by
  cases op with
  | keep => rfl
  | advance r => rfl
  | push r t => cases t <;> simp [MainOp.output,OutputShadow.pushToken,OutputShadow.withSpine] <;> rfl
  | pad r n =>
    cases ht : a.tokens with
    | nil => contradiction
    | cons t ts =>
      cases t <;> simp [MainOp.output,OutputShadow.padToken,OutputShadow.withSpine,ht]

theorem outputStep_spine (v : ExactControl) (t : ExtendedToken) (a : OutputShadow)
    (spine : List ExtendedToken) (h : a.tokens≠[]) :
    outputStep v t (a.withSpine spine)=(outputStep v t a).withSpine spine := by
  unfold outputStep
  rw [MainOp.output_spine _ _ _ h]
  rfl

theorem outputStep_nonempty (v : ExactControl) (t : ExtendedToken) (a : OutputShadow)
    (h : a.tokens≠[]) : (outputStep v t a).tokens≠[] :=
  MainOp.output_nonempty _ _ h

theorem outputFinish_spine (v : ExactControl) (ts : List ExtendedToken) (a : OutputShadow)
    (spine : List ExtendedToken) (h : a.tokens≠[]) :
    outputFinish v ts (a.withSpine spine)=
      ((outputFinish v ts a).1,(outputFinish v ts a).2.withSpine spine) := by
  cases ts with
  | nil => simp [outputFinish_nil]
  | cons t ts =>
    rw [outputFinish_step,outputFinish_step,outputStep_spine _ _ _ _ h]
    exact outputFinish_spine _ _ _ spine (outputStep_nonempty _ _ _ h)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem outputFinish_nonempty (v : ExactControl) (ts : List ExtendedToken) (a : OutputShadow)
    (h : a.tokens≠[]) : (outputFinish v ts a).2.tokens≠[] := by
  cases ts with
  | nil => simpa [outputFinish_nil] using h
  | cons t ts =>
    rw [outputFinish_step]
    exact outputFinish_nonempty _ _ _ (outputStep_nonempty _ _ _ h)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem outputClose_spine (v : ExactControl) (a : OutputShadow) (spine : List ExtendedToken)
    (h : a.tokens≠[]) :
    outputClose v (a.withSpine spine)=(outputClose v a).map (fun b=>b.withSpine spine) := by
  cases v with
  | dormant n d o => rfl
  | stable q =>
    cases q <;> simp only [outputClose] <;> try rfl
    all_goals rw [MainOp.output_spine _ _ _ h]; rfl

/-- Every frozen token is marker-free. -/
theorem frozenDebt_markers (d c : Nat) (ts : List ExtendedToken)
    (h : frozenDebt d ts=some c) : markerCount ts=0 := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    simp only [frozenDebt] at h
    cases he : frozenDebtStep d t with
    | none => simp [he] at h
    | some e =>
      simp only [he,Option.bind_some] at h
      have H := ih e h
      have K : t.marker=0 := by cases t <;> simp [frozenDebtStep] at he <;> rfl
      simp [markerCount,H,K]

#print axioms outputFinish_frozenDebt
#print axioms outputFinish_spine

structure SpineCut where
  debt : Nat
  head : ExtendedToken
  rest : List ExtendedToken
  deriving DecidableEq, Repr

def SpineCut.valid (c : SpineCut) : Prop := (frozenDebtStep c.debt c.head).isSome

/-- Retain the last fixed frame, since padding may still change it.
Every earlier fixed frame can be discarded permanently. -/
def spineTrim (d : Nat) (t : ExtendedToken) : List ExtendedToken → SpineCut
  | [] => ⟨d,t,[]⟩
  | u::us =>
    match frozenDebtStep d t with
    | none => ⟨d,t,u::us⟩
    | some c =>
      if (frozenDebtStep c u).isSome then spineTrim c u us
      else ⟨d,t,u::us⟩

theorem spineTrim_spec (d : Nat) (t : ExtendedToken) (ts : List ExtendedToken) :
    let c:=spineTrim d t ts
    ∃ p, t::ts=p++c.head::c.rest ∧ frozenDebt d p=some c.debt := by
  induction ts generalizing d t with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons u us ih =>
    rw [spineTrim]
    cases h : frozenDebtStep d t with
    | none => simp only [h]; exact ⟨[],rfl,rfl⟩
    | some c =>
      simp only [h]
      split
      · obtain ⟨p,hp,hd⟩:=ih c u
        exact ⟨t::p,by simp [hp],by simp [frozenDebt,h,hd]⟩
      · exact ⟨[],rfl,rfl⟩

theorem spineTrim_valid (d : Nat) (t : ExtendedToken) (ts : List ExtendedToken)
    (h : (frozenDebtStep d t).isSome) : (spineTrim d t ts).valid := by
  induction ts generalizing d t with
  | nil => exact h
  | cons u us ih =>
    rw [spineTrim]
    cases he : frozenDebtStep d t with
    | none => simp [he] at h
    | some c =>
      simp only [he]
      split
      · rename_i hu
        exact ih c u hu
      · exact h

def OutputShadow.frozenBase (a : OutputShadow) (d : Nat) : Prop :=
  ∃ ts t, a.tokens=ts++[t] ∧ (frozenDebtStep d t).isSome

theorem MainOp.output_frozenBase (op : MainOp) (a : OutputShadow) (d : Nat)
    (h : a.frozenBase d) : (op.output a).frozenBase d := by
  obtain ⟨ts,t,ht,hf⟩:=h
  cases ts with
  | nil =>
    have H : a.tokens=[t] := by simpa using ht
    cases op with
    | keep => exact ⟨[],t,ht,hf⟩
    | advance r => exact ⟨[],t,ht,hf⟩
    | push r u =>
      cases u <;> simp only [MainOp.output,OutputShadow.pushToken,H]
      all_goals first | exact ⟨[_],t,rfl,hf⟩ | (split <;> exact ⟨[_],t,rfl,hf⟩)
    | pad r n =>
      cases t with
      | counter k =>
        exact ⟨[],.counter (n+1+k),by simp [MainOp.output,OutputShadow.padToken,H],
          by simp [frozenDebtStep]⟩
      | second =>
        exact ⟨[],.counter n,by simp [MainOp.output,OutputShadow.padToken,H],
          by simp [frozenDebtStep]⟩
      | first => simp [frozenDebtStep] at hf
      | pass => simp [frozenDebtStep] at hf
      | sealed k => simp [frozenDebtStep] at hf
  | cons u us =>
    let b : OutputShadow := {a with tokens:=u::us}
    have hsp : a=b.withSpine [t] := by
      cases a
      simp_all [b,OutputShadow.withSpine]
    rw [hsp,MainOp.output_spine _ _ _ (by simp [b])]
    exact ⟨(op.output b).tokens,t,rfl,hf⟩

theorem outputStep_frozenBase (v : ExactControl) (t : ExtendedToken) (a : OutputShadow) (d : Nat)
    (h : a.frozenBase d) : (outputStep v t a).frozenBase d :=
  MainOp.output_frozenBase _ _ _ h

theorem outputFinish_frozenBase (v : ExactControl) (ts : List ExtendedToken) (a : OutputShadow)
    (d : Nat) (h : a.frozenBase d) : (outputFinish v ts a).2.frozenBase d := by
  cases ts with
  | nil => simpa [outputFinish_nil] using h
  | cons t ts =>
    rw [outputFinish_step]
    exact outputFinish_frozenBase _ _ _ d (outputStep_frozenBase _ _ _ _ h)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem outputClose_frozenBase (v : ExactControl) (a b : OutputShadow) (d : Nat)
    (h : a.frozenBase d) (he : outputClose v a=some b) : b.frozenBase d := by
  cases v with
  | dormant n e o => simp [outputClose] at he
  | stable q =>
    cases q <;> simp only [outputClose,Option.some.injEq] at he
    all_goals try contradiction
    all_goals subst b; exact MainOp.output_frozenBase _ _ _ h

structure SpineRoot where
  cut : SpineCut
  exp : Nat
  deriving DecidableEq, Repr

def SpineRoot.represents (c : SpineRoot) (v : WordRoot) : Prop :=
  v.exp=c.exp ∧ ∃ p, frozenDebt 0 p=some c.cut.debt ∧
    v.tokens=(p++c.cut.head::c.cut.rest).reverse

def SpineRoot.eval (c : SpineRoot) : Option OutputShadow :=
  let p:=outputFinish (.stable .c0) ((c.cut.head::c.cut.rest)++aExceptionBits 0 c.exp)
    ⟨[],0,-2*(c.cut.debt:Int)⟩
  outputClose p.1 p.2

theorem wordEpoch_dropFrozen (ps : List ExtendedToken) (c : SpineRoot)
    (h : frozenDebt 0 ps=some c.cut.debt) (hf : c.cut.valid) :
    wordEpoch (ps++c.cut.head::c.cut.rest).reverse c.exp=
      c.eval.map (fun b=>b.withSpine ps.reverse) := by
  obtain ⟨d,hd⟩ : ∃ d,frozenDebtStep c.cut.debt c.cut.head=some d := by
    cases he : frozenDebtStep c.cut.debt c.cut.head with
    | none => simp [SpineCut.valid,he] at hf
    | some d => exact ⟨d,rfl⟩
  have H := outputFinish_frozenDebt ps ⟨[],0,0⟩ 0 c.cut.debt (by decide) h
  have ha := outputStep_frozen ⟨ps.reverse,0,-2*(c.cut.debt:Int)⟩ c.cut.debt d c.cut.head rfl hd
  have hb := outputStep_frozen ⟨[],0,-2*(c.cut.debt:Int)⟩ c.cut.debt d c.cut.head rfl hd
  unfold wordEpoch SpineRoot.eval
  rw [List.reverse_reverse,List.append_assoc,outputFinish_append,H]
  simp only [List.append_nil,Prod.fst,Prod.snd,List.cons_append]
  rw [outputFinish_step,outputFinish_step,ha.2,hb.2]
  simp only [exactStep,ha.1,Prod.fst,Prod.snd]
  let a : OutputShadow := ⟨[c.cut.head],0,-2*(d:Int)⟩
  change outputClose (outputFinish (.stable .c0) (c.cut.rest++aExceptionBits 0 c.exp)
    (a.withSpine ps.reverse)).1
    (outputFinish (.stable .c0) (c.cut.rest++aExceptionBits 0 c.exp)
    (a.withSpine ps.reverse)).2=_
  rw [outputFinish_spine _ _ _ _ (by simp [a])]
  exact outputClose_spine _ _ _ (outputFinish_nonempty _ _ _ (by simp [a]))

theorem SpineRoot.eval_frozenBase (c : SpineRoot) (h : c.cut.valid)
    {a : OutputShadow} (he : c.eval=some a) : a.frozenBase c.cut.debt := by
  obtain ⟨d,hd⟩ : ∃ d,frozenDebtStep c.cut.debt c.cut.head=some d := by
    cases h0 : frozenDebtStep c.cut.debt c.cut.head with
    | none => simp [SpineCut.valid,h0] at h
    | some d => exact ⟨d,rfl⟩
  have hb := outputStep_frozen ⟨[],0,-2*(c.cut.debt:Int)⟩ c.cut.debt d c.cut.head rfl hd
  unfold SpineRoot.eval at he
  simp only [List.cons_append,outputFinish_step,exactStep,hb.1,hb.2] at he
  let b : OutputShadow := ⟨[c.cut.head],0,-2*(d:Int)⟩
  have hf : b.frozenBase c.cut.debt := ⟨[],c.cut.head,rfl,h⟩
  exact outputClose_frozenBase _ _ _ _ (outputFinish_frozenBase _ _ _ _ hf) he

/-- Compressed recurrence: retain only the debt of the permanently
frozen spine, its last still-editable frame, and the active word. -/
def spineStep (c : SpineRoot) : Option SpineRoot := do
  let a ← c.eval
  if a.error=0 then
    match a.tokens.reverse with
    | [] => none
    | t::ts =>
      let r:=spineTrim c.cut.debt t ts
      some ⟨r,2*(markerCount (c.cut.head::c.cut.rest)+2-markerCount a.tokens)⟩
  else none

#print axioms wordEpoch_dropFrozen
#print axioms SpineRoot.eval_frozenBase

/-- Bisimulation on every represented word, including simultaneous
failure. The discarded spine is never needed again. -/
theorem spineStep_bisim (c : SpineRoot) (v : WordRoot)
    (hv : c.cut.valid) (hr : c.represents v) :
    match spineStep c,wordStep v with
    | none,none => True
    | some c',some v' => c'.cut.valid ∧ c'.represents v'
    | _,_ => False := by
  obtain ⟨he,ps,hps,ht⟩:=hr
  have H := wordEpoch_dropFrozen ps c hps hv
  have hm : markerCount ps=0 := frozenDebt_markers _ _ _ hps
  have hmark : markerCount v.tokens=markerCount (c.cut.head::c.cut.rest) := by
    rw [ht,markerCount_reverse,markerCount_append,hm,Nat.zero_add]
  unfold wordStep spineStep
  rw [ht,he,H]
  cases ha : c.eval with
  | none => simp
  | some a =>
    simp only [Option.map_some,Bind.bind,Option.bind,OutputShadow.withSpine]
    by_cases hz : a.error=0
    · simp only [hz,ite_true]
      obtain ⟨us,t,hu,hf⟩:=c.eval_frozenBase hv ha
      have hrev : a.tokens.reverse=t::us.reverse := by simp [hu,List.reverse_append]
      rw [hrev]
      dsimp only
      let z := spineTrim c.cut.debt t us.reverse
      change z.valid ∧
        (⟨z,2*(markerCount (c.cut.head::c.cut.rest)+2-markerCount a.tokens)⟩:SpineRoot).represents
          ⟨a.tokens++ps.reverse,2*(markerCount (ps++c.cut.head::c.cut.rest).reverse+2-
            markerCount (a.tokens++ps.reverse))⟩
      refine ⟨spineTrim_valid _ _ _ hf,?_⟩
      obtain ⟨p,hp,hpd⟩:=spineTrim_spec c.cut.debt t us.reverse
      constructor
      · change 2*(markerCount (ps++c.cut.head::c.cut.rest).reverse+2-markerCount (a.tokens++ps.reverse))=
          2*(markerCount (c.cut.head::c.cut.rest)+2-markerCount a.tokens)
        rw [markerCount_reverse,markerCount_append,hm,Nat.zero_add,markerCount_append,markerCount_reverse,hm,Nat.add_zero]
        simp only [Nat.add_zero]
      · refine ⟨ps++p,?_,?_⟩
        · rw [frozenDebt_append,hps]
          exact hpd
        · change a.tokens++ps.reverse=((ps++p)++z.head::z.rest).reverse
          rw [List.append_assoc,← hp,← hrev,List.reverse_append,List.reverse_reverse]
    · simp [hz]

def spineSeed : SpineRoot :=
  ⟨⟨22,.counter 1,[.pass,.second,.first,.first,.first,.second,.first,.second,.second,.second,.first]⟩,4⟩

theorem spineSeed_valid : spineSeed.cut.valid := by unfold SpineCut.valid; decide

theorem spineSeed_represents : spineSeed.represents wordSeed := by
  refine ⟨by decide,[.counter 0,.counter 1,.counter 1,.counter 1],by decide,by decide⟩

def spineRun : Nat → SpineRoot → Option SpineRoot
  | 0,c => some c
  | n+1,c => (spineStep c).bind (spineRun n)

theorem spineRun_iff (n : Nat) (c : SpineRoot) (v : WordRoot)
    (hv : c.cut.valid) (hr : c.represents v) :
    (spineRun n c).isSome=(wordRun n v).isSome := by
  induction n generalizing c v with
  | zero => rfl
  | succ n ih =>
    have H := spineStep_bisim c v hv hr
    rw [spineRun,wordRun]
    cases hc : spineStep c <;> cases hw : wordStep v <;> rw [hc,hw] at H
    · rfl
    · contradiction
    · contradiction
    · exact ih _ _ H.1 H.2

/-- Totality of the compressed recurrence is exactly totality of
the original word-only proof strategy. It is not a lossy abstraction. -/
theorem spine_total_iff :
    (∀ n,(spineRun n spineSeed).isSome) ↔ (∀ n,(wordRun n wordSeed).isSome) := by
  constructor <;> intro H n
  · rw [← spineRun_iff n spineSeed wordSeed spineSeed_valid spineSeed_represents]
    exact H n
  · rw [spineRun_iff n spineSeed wordSeed spineSeed_valid spineSeed_represents]
    exact H n

theorem spine_total_no_halt (h : ∀ n,(spineRun n spineSeed).isSome) :
    ∀ n,¬ RawHalt n (decode start) := word_total_no_halt (spine_total_iff.1 h)

#print axioms spineStep_bisim
#print axioms spineSeed_represents
#print axioms spine_total_no_halt
end H013Separator
