import H013ScalarDormant

namespace H013Separator
open Mode

inductive RecoveryView where
  | stable (q : RecoveryMode) (net : NetView)
  | dormant (v : DormantView)
  deriving DecidableEq, Repr

def RecoveryShape.view (s : RecoveryShape) : RecoveryView :=
  match s with
  | .stable q fs bs => .stable q (netView fs bs)
  | .dormant outer x fs bs => .dormant (dormantView outer fs x bs)

def initialDormant (d : ActivationKind) (w : Nat) (odd : Bool) (v : NetView) : RecoveryView :=
  .dormant ⟨⟨[],2^(w-1),w⟩,d,odd,v⟩

def eView (t : ExtendedToken) (v : NetView) : RecoveryView :=
  match t with
  | .counter n => initialDormant .bare (n+2) false v
  | .sealed n => initialDormant .one (n+1) false v
  | .first => initialDormant .bare 1 true v
  | .second => initialDormant .bare 1 false v
  | .pass => initialDormant .one 1 true v

theorem eView_eq (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool) :
    (RecoveryShape.dormant [] t.eDormant fs bs).view=eView t (netView fs bs) := by
  cases t with
  | counter n =>
    have H := extendedSize_nil_low (List.replicate (n+2) false) (by simp) (by simp [bval_zeros])
    simp [RecoveryShape.view,dormantView,eView,initialDormant,ExtendedToken.eDormant,netView,
      exceptionSignature,H,bval_zeros]
  | sealed n =>
    have H := extendedSize_nil_low (List.replicate (n+1) false) (by simp) (by simp [bval_zeros])
    simp [RecoveryShape.view,dormantView,eView,initialDormant,ExtendedToken.eDormant,netView,
      exceptionSignature,H,bval_zeros]
  | first => rfl
  | second => rfl
  | pass => rfl

theorem f2SealView_eq (n : Nat) (fs : List ExtendedFrame) (bs : List Bool) :
    (RecoveryShape.dormant [] (f2SealDormant n) fs bs).view=
      initialDormant .two (n+1) false (netView fs bs) := by
  have H := extendedSize_nil_low (List.replicate (n+1) false) (by simp) (by simp [bval_zeros])
  simp [RecoveryShape.view,dormantView,initialDormant,f2SealDormant,netView,
    exceptionSignature,H,bval_zeros]

/-- A deterministic phase-free recovery transition. None denotes a
guard not covered by the typed calculus, NOT halting of the raw machine.
The pending list can grow when a dormant register activates. -/
def recoveryViewStep (s : RecoveryView) (ts : List ExtendedToken) :
    Option (RecoveryView × List ExtendedToken) :=
  match ts with
  | [] => none
  | t::rest =>
    match s with
    | .stable .c0 v => if 1<v.size then some (.stable t.c0Mode (v.c0Next t),rest) else none
    | .stable .f v =>
      if t=.first ∧ v.size≤1 then none else some (.stable .f (v.fNext t),rest)
    | .stable .e v => some (eView t v,rest)
    | .stable .f2 v =>
      let u := match t with
        | .counter n => RecoveryView.stable .f (v.push (.sealed (n+1)))
        | .first => .stable .f (v.push .pass)
        | .second => .stable .f (v.push (.sealed 0))
        | .sealed n => initialDormant .two (n+1) false v
        | .pass => initialDormant .two 1 true v
      some (u,rest)
    | .dormant v =>
      if t=.first ∧ v.localNet.size≤1 then
        if v.d.demand<v.tailNet.size then
          some (.stable v.frontier v.activate,v.localNet.tokens.reverse++(.second::rest))
        else none
      else some (.dormant {v with localNet:=v.localNet.fNext t},rest)

private theorem token_path {s v : RecoveryShape} {T : List Nat} (hT : GoodWord T)
    (t : ExtendedToken) (ts : List ExtendedToken) (U : List Nat) {k : Nat}
    (hfeed : Feed k (s.state T) t.word (v.state T)) :
    Path k (offer (s.state T) (((t::ts).map ExtendedToken.word).flatten++U))
      (offer (v.state T) ((ts.map ExtendedToken.word).flatten++U)) := by
  simpa [List.append_assoc] using recovery_feed_path hT hfeed ((ts.map ExtendedToken.word).flatten++U)

/-- Every successful abstract step has a concrete source-level path.
This is a forward simulation, sufficient to transfer any infinite
positive-clock arithmetic orbit to nonhalting of H013. -/
theorem recoveryViewStep_sound (s : RecoveryShape) (ts us : List ExtendedToken)
    (v : RecoveryView) (T U : List Nat) (hT : GoodWord T) (hv : s.valid)
    (hstep : recoveryViewStep s.view ts=some (v,us)) :
    ∃ (s' : RecoveryShape) (K : Nat), s'.valid ∧ s'.view=v ∧ 0<K ∧
      Path K (offer (s.state T) ((ts.map ExtendedToken.word).flatten++U))
        (offer (s'.state T) ((us.map ExtendedToken.word).flatten++U)) := by
  cases ts with
  | nil => simp [recoveryViewStep] at hstep
  | cons t ts =>
    cases s with
    | stable q fs bs =>
      let L := extendedWord fs (1::(bitsL bs++T))
      have hg := extended_good fs (good_one (good_append (bits_good bs) hT))
      obtain ⟨hw,hb⟩ := hv
      cases q with
      | c0 =>
        by_cases hfit : 1<extendedSize fs bs
        · simp [recoveryViewStep,RecoveryShape.view,netView,hfit] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          obtain ⟨gs,cs,k,hl,hp,he,hfeed⟩ := C0_view_token t fs bs T hT hw hb hfit
          have hf : Feed k ((RecoveryShape.stable .c0 fs bs).state T) t.word ((RecoveryShape.stable t.c0Mode gs cs).state T) := hfeed
          exact ⟨.stable t.c0Mode gs cs,k,⟨hl,hp⟩,congrArg (RecoveryView.stable t.c0Mode) he,
            recovery_feed_positive hT t hf,token_path hT t ts U hf⟩
        · simp [recoveryViewStep,RecoveryShape.view,netView,hfit] at hstep
      | f =>
        by_cases hfit : t=.first ∧ extendedSize fs bs≤1
        · simp [recoveryViewStep,RecoveryShape.view,netView,hfit] at hstep
        · simp [recoveryViewStep,RecoveryShape.view,netView,hfit] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          obtain ⟨gs,cs,k,hl,hp,he,hfeed⟩ := F_view_token t fs bs T hT (by
            intro ht; have H : ¬ extendedSize fs bs≤1 := fun hn => hfit ⟨ht,hn⟩; omega)
          have hf : Feed k ((RecoveryShape.stable .f fs bs).state T) t.word ((RecoveryShape.stable .f gs cs).state T) := hfeed
          exact ⟨.stable .f gs cs,k,⟨by omega,by omega⟩,congrArg (RecoveryView.stable .f) he,
            recovery_feed_positive hT t hf,token_path hT t ts U hf⟩
      | e =>
        simp [recoveryViewStep,RecoveryShape.view] at hstep
        obtain ⟨rfl,rfl⟩ := hstep
        obtain ⟨k,hk,hx,hfeed⟩ := E_dormant_create t L hg
        have hf : Feed k ((RecoveryShape.stable .e fs bs).state T) t.word ((RecoveryShape.dormant [] t.eDormant fs bs).state T) := hfeed
        exact ⟨.dormant [] t.eDormant fs bs,k,⟨hw,hb,hx⟩,eView_eq t fs bs,hk,
          token_path hT t ts U hf⟩
      | f2 =>
        cases t with
        | counter n =>
          simp [recoveryViewStep,RecoveryShape.view] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          obtain ⟨k,he,hfeed⟩ := F2_view_bridge (.counter n) fs bs T hT
          have hf : Feed k ((RecoveryShape.stable .f2 fs bs).state T) (ExtendedToken.counter n).word ((RecoveryShape.stable .f ((F2Bridge.counter n).frame::fs) bs).state T) := hfeed
          exact ⟨.stable .f ((F2Bridge.counter n).frame::fs) bs,k,⟨hw,hb⟩,congrArg (RecoveryView.stable .f) he,
            recovery_feed_positive hT (.counter n) hf,token_path hT (.counter n) ts U hf⟩
        | second =>
          simp [recoveryViewStep,RecoveryShape.view] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          obtain ⟨k,he,hfeed⟩ := F2_view_bridge .second fs bs T hT
          have hf : Feed k ((RecoveryShape.stable .f2 fs bs).state T) (ExtendedToken.second).word ((RecoveryShape.stable .f (F2Bridge.second.frame::fs) bs).state T) := hfeed
          exact ⟨.stable .f (F2Bridge.second.frame::fs) bs,k,⟨hw,hb⟩,congrArg (RecoveryView.stable .f) he,
            recovery_feed_positive hT .second hf,token_path hT .second ts U hf⟩
        | first =>
          simp [recoveryViewStep,RecoveryShape.view] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          obtain ⟨k,he,hfeed⟩ := F2_view_bridge .first fs bs T hT
          have hf : Feed k ((RecoveryShape.stable .f2 fs bs).state T) (ExtendedToken.first).word ((RecoveryShape.stable .f (F2Bridge.first.frame::fs) bs).state T) := hfeed
          exact ⟨.stable .f (F2Bridge.first.frame::fs) bs,k,⟨hw,hb⟩,congrArg (RecoveryView.stable .f) he,
            recovery_feed_positive hT .first hf,token_path hT .first ts U hf⟩
        | sealed n =>
          simp [recoveryViewStep,RecoveryShape.view] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          have hf : Feed (13+6*n) ((RecoveryShape.stable .f2 fs bs).state T) (ExtendedToken.sealed n).word ((RecoveryShape.dormant [] (f2SealDormant n) fs bs).state T) := F2_seal_dormant n L hg
          exact ⟨.dormant [] (f2SealDormant n) fs bs,13+6*n,⟨hw,hb,by simp [f2SealDormant]⟩,
            f2SealView_eq n fs bs,by omega,token_path hT (.sealed n) ts U hf⟩
        | pass =>
          simp [recoveryViewStep,RecoveryShape.view] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          have hf : Feed 23 ((RecoveryShape.stable .f2 fs bs).state T) ExtendedToken.pass.word ((RecoveryShape.dormant [] f2PassDormant fs bs).state T) := F2_pass_dormant L hg
          exact ⟨.dormant [] f2PassDormant fs bs,23,⟨hw,hb,by decide⟩,rfl,by omega,
            token_path hT .pass ts U hf⟩
    | dormant outer x fs bs =>
      obtain ⟨hw,hb,hx⟩ := hv
      let W := extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T))))
      let V := (ts.map ExtendedToken.word).flatten++U
      by_cases hfit : t=.first ∧ extendedSize outer x.bits≤1
      · obtain ⟨rfl,hsize⟩ := hfit
        by_cases htail : x.d.demand<extendedSize fs bs
        · have hs : extendedSize outer x.bits=1 := by unfold extendedSize at *; omega
          simp [recoveryViewStep,RecoveryShape.view,dormantView,netView,hsize,htail] at hstep
          obtain ⟨rfl,rfl⟩ := hstep
          have hbad : 2^x.bits.length≤bval x.bits+2*extendedDemand outer 1 := by
            by_cases hsafe : bval x.bits+2*extendedDemand outer 1<2^x.bits.length
            · have H := (extendedSafeLimit_iff outer x.bits 1).1 hsafe
              unfold extendedSize at hs; omega
            · omega
          obtain ⟨gs,cs,k,hl,hp,hview,hk,hpath⟩ :=
            dormant_activate_view x outer fs bs T (1::1::0::V) hT hx hbad htail
          have hfront : x.frontier=(dormantView outer fs x bs).frontier := by
            by_cases h : bval x.bits%2=0 <;> simp [DormantSpec.frontier,DormantView.frontier,dormantView,h]
          refine ⟨.stable x.frontier gs cs,9+k,⟨by omega,by omega⟩,?_,by omega,?_⟩
          · simp only [RecoveryShape.view,hview,hfront]
            have H : (bval x.bits%2!=0)=(bval x.bits%2==1) := by
              have H0 : bval x.bits%2<2 := Nat.mod_lt _ (by decide)
              by_cases he : bval x.bits%2=0
              · simp [he]
              · have he' : bval x.bits%2=1 := by omega
                simp [he']
            unfold dormantView netView
            rw [H]
          · have hstart := F12_enter W V
            simpa [RecoveryShape.state,ExtendedToken.word,V,W,List.append_assoc] using path_append hstart hpath
        · simp [recoveryViewStep,RecoveryShape.view,dormantView,netView,hsize,htail] at hstep
      · simp [recoveryViewStep,RecoveryShape.view,dormantView,netView,hfit] at hstep
        obtain ⟨rfl,rfl⟩ := hstep
        obtain ⟨gs,ys,k,hl,hp,hview,hfeed⟩ := dormant_view_token t outer fs x bs T hT (by
          intro ht; have H : ¬ extendedSize outer x.bits≤1 := fun hn => hfit ⟨ht,hn⟩; omega)
        refine ⟨.dormant gs ⟨x.d,ys⟩ fs bs,k,⟨hw,hb,by simpa using show 0<ys.length by omega⟩,
          ?_,?_,token_path hT t ts U hfeed⟩
        · simp [RecoveryShape.view,dormantView,hp,netView]
          simpa [netView] using hview
        · exact recovery_feed_positive hT t hfeed

#print axioms recoveryViewStep_sound
end H013Separator
