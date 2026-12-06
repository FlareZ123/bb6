import H013RecoveryView

namespace H013Separator
open Mode

/-- A root is represented by a stable or dormant network; its phases
are deliberately absent from the arithmetic state. -/
inductive RootShape where
  | stable (fs : List ExtendedFrame) (bs : List Bool)
  | dormant (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool)

def RootShape.state : RootShape → State
  | .stable fs bs => ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
  | .dormant outer fs x bs => ⟨A,4::dormantRootWord outer fs x bs,[]⟩

def RootShape.valid : RootShape → Prop
  | .stable fs bs => (RecoveryShape.stable .f fs bs).valid
  | .dormant outer fs x bs => (RecoveryShape.dormant outer x fs bs).valid

def RootShape.view : RootShape → RecoveryView
  | .stable fs bs => .stable .f (netView fs bs)
  | .dormant outer fs x bs => .dormant (dormantView outer fs x bs)

def NetView.epochTokens (v : NetView) : List ExtendedToken :=
  v.tokens.reverse ++ aExceptionBits v.size v.size.log2

def rootViewReset : RecoveryView → Option (RecoveryView × List ExtendedToken)
  | .stable .f v =>
    some (.stable .c0 ⟨[],2^v.width,v.width+1⟩,v.epochTokens)
  | .dormant v =>
    if v.d.demand<v.tailNet.size then
      some (.stable v.frontier v.activate,v.localNet.epochTokens)
    else none
  | _ => none

private theorem log2_quotient {s : Nat} (hs : 0<s) : s / 2^s.log2 = 1 := by
  have hp := Nat.two_pow_pos s.log2
  have h1 := (Nat.le_div_iff_mul_le hp).2
    (show 1*2^s.log2≤s by simpa using Nat.log2_self_le (Nat.ne_of_gt hs))
  have h2 := (Nat.div_lt_iff_lt_mul hp).2
    (show s<2*2^s.log2 by
      have H := Nat.lt_log2_self (n:=s)
      rw [Nat.pow_succ] at H
      omega)
  omega

/-- Full dormant epochs, not just individual successful F requests.
The entire pending continuation is determined by the starting view. -/
theorem dormant_A_epoch_view (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (hv : (RecoveryShape.dormant outer x fs bs).valid)
    (hf : x.d.demand<extendedSize fs bs) :
    ∃ (s : RecoveryShape) (K : Nat), s.valid ∧
      s.view=.stable (dormantView outer fs x bs).frontier
        (dormantView outer fs x bs).activate ∧ 0<K ∧
      Path K ⟨A,4::dormantRootWord outer fs x bs,[]⟩
        (offer (s.state []) (((netView outer x.bits).epochTokens.map ExtendedToken.word).flatten++closeWord)) := by
  obtain ⟨hw,he,hx⟩ := hv
  let L := extendedWord fs (1::bitsL bs)
  have hg : GoodWord L := extended_good fs (good_one (bits_good bs))
  have hp : 0<extendedSize outer x.bits := by unfold extendedSize; omega
  let n := (extendedSize outer x.bits).log2
  obtain ⟨gs,ys,j,hl,hpar,hsize,hsig,hpath⟩ :=
    A_range_signature n outer x.bits (x.d.delimiter++L) (x.d.good hg)
      (Nat.log2_self_le (Nat.ne_of_gt hp))
  have hq : extendedSize gs ys=1 := hsize.trans (log2_quotient hp)
  let y : DormantSpec := ⟨x.d,ys⟩
  have hbad : 2^ys.length≤bval ys+2*extendedDemand gs 1 := by
    by_cases hsafe : bval ys+2*extendedDemand gs 1<2^ys.length
    · have H := (extendedSafeLimit_iff gs ys 1).1 hsafe
      unfold extendedSize at hq
      omega
    · omega
  obtain ⟨us,cs,k,hl',hpar',hview,hk,hact⟩ :=
    dormant_activate_view y gs fs bs [] closeWord (by simp [GoodWord])
      (by change 0<ys.length; omega) hbad hf
  let W := dormantRootWord gs fs y bs
  have hstart := path_append (A4_return W) (A100_sweep 0 W)
  have H : Path k ⟨D,W,closeWord⟩
    (offer ((RecoveryShape.stable y.frontier us cs).state [])
      (((exceptionSignature gs ys).map ExtendedToken.word).flatten++closeWord)) := by
    simpa [W,dormantRootWord,RecoveryShape.state,y] using hact
  have hvw : (dormantView gs fs y bs).activate=(dormantView outer fs x bs).activate := by
    simp [DormantView.activate,dormantView,netView,y,hl,hpar]
  have hfront : y.frontier=(dormantView outer fs x bs).frontier := by
    by_cases h : bval x.bits%2=0 <;> simp [DormantSpec.frontier,DormantView.frontier,dormantView,y,hpar,h]
  refine ⟨.stable y.frontier us cs,j+(23+k),⟨by omega,by omega⟩,?_,by omega,?_⟩
  · simp only [RecoveryShape.view,hview,hvw,hfront]
  · have hpath' : Path j ⟨A,4::dormantRootWord outer fs x bs,[]⟩ ⟨A,4::W,[]⟩ := by
      simpa [W,dormantRootWord,DormantSpec.word,y,L,List.append_assoc] using hpath
    have H' := path_append hpath' (path_append hstart H)
    simpa [NetView.epochTokens,netView,hsig,n,Nat.add_assoc] using H'

theorem rootViewReset_sound (r : RootShape) (hv : r.valid)
    (v : RecoveryView) (ts : List ExtendedToken)
    (hstep : rootViewReset r.view=some (v,ts)) :
    ∃ (s : RecoveryShape) (K : Nat), s.valid ∧ s.view=v ∧ 0<K ∧
      Path K r.state (offer (s.state []) ((ts.map ExtendedToken.word).flatten++closeWord)) := by
  cases r with
  | stable fs bs =>
    obtain ⟨hw,he⟩ := hv
    have hp : 0<extendedSize fs bs := by unfold extendedSize; omega
    simp [RootShape.view,rootViewReset] at hstep
    obtain ⟨rfl,rfl⟩ := hstep
    let cs := List.replicate (bs.length+1) false
    obtain ⟨k,hk,hpath⟩ := stable_A_epoch_exact_tokens fs bs hw he
      (extendedSize fs bs).log2 (Nat.log2_self_le (Nat.ne_of_gt hp)) Nat.lt_log2_self
    have hsize := extendedSize_nil_low cs (by simp [cs]) (by simp [cs,bval_zeros])
    refine ⟨.stable .c0 [] cs,k,⟨by simp [cs],by simp [cs,bval_zeros]⟩,?_,hk,?_⟩
    · simp [RecoveryShape.view,netView,exceptionSignature,cs,hsize]
    · simpa [RootShape.state,RecoveryShape.state,NetView.epochTokens,netView,cs] using hpath
  | dormant outer fs x bs =>
    by_cases hf : x.d.demand<extendedSize fs bs
    · simp [RootShape.view,rootViewReset,dormantView,netView,hf] at hstep
      obtain ⟨rfl,rfl⟩ := hstep
      simpa [RootShape.state,dormantView,netView] using dormant_A_epoch_view outer fs x bs hv hf
    · simp [RootShape.view,rootViewReset,dormantView,netView,hf] at hstep

def rootViewClose : RecoveryView → Option RecoveryView
  | .stable .c0 _ => none
  | .stable .f v => some (.stable .f (v.push .second))
  | .stable .f2 v => some (.stable .f (v.push (.sealed 0)))
  | .stable .e v => some (initialDormant .bare 1 false v)
  | .dormant v => some (.dormant {v with localNet:=v.localNet.push .second})

theorem rootViewClose_sound (s : RecoveryShape) (hv : s.valid)
    (v : RecoveryView) (hstep : rootViewClose s.view=some v) :
    ∃ (r : RootShape) (K : Nat), r.valid ∧ r.view=v ∧ 0<K ∧
      Path K (offer (s.state []) closeWord) r.state := by
  cases s with
  | stable q fs bs =>
    obtain ⟨hw,he⟩ := hv
    let W := extendedWord fs (1::bitsL bs)
    cases q with
    | c0 => simp [rootViewClose,RecoveryShape.view] at hstep
    | f =>
      simp [rootViewClose,RecoveryShape.view] at hstep
      subst v
      exact ⟨.stable (.double::fs) bs,13,⟨hw,he⟩,
        congrArg (RecoveryView.stable .f) (netView_push .second fs bs),by decide,
        by simpa [W,RootShape.state,RecoveryShape.state,recoveryState,offer,closeWord,extendedWord] using F_close_root W⟩
    | f2 =>
      simp [rootViewClose,RecoveryShape.view] at hstep
      subst v
      exact ⟨.stable (.sealed []::fs) bs,16,⟨hw,he⟩,
        congrArg (RecoveryView.stable .f) (netView_push (.sealed 0) fs bs),by decide,
        by simpa [W,RootShape.state,RecoveryShape.state,recoveryState,offer,closeWord,extendedWord,sealBlock] using F2_close_root W⟩
    | e =>
      simp [rootViewClose,RecoveryShape.view] at hstep
      subst v
      exact ⟨.dormant [] fs eCloseDormant bs,13,⟨hw,he,by decide⟩,rfl,by decide,
        by simpa [W,RootShape.state,RecoveryShape.state,recoveryState,offer,closeWord,dormantRootWord,eCloseDormant,DormantSpec.word,ActivationKind.delimiter,bitsL,extendedWord] using E_close_root W⟩
  | dormant outer x fs bs =>
    simp [rootViewClose,RecoveryShape.view] at hstep
    subst v
    refine ⟨.dormant (.double::outer) fs x bs,13,hv,?_,by decide,?_⟩
    · simp only [RootShape.view,dormantView]
      rw [show netView (.double::outer) x.bits=(netView outer x.bits).push .second from netView_push .second outer x.bits]
    · simpa [RootShape.state,RecoveryShape.state,offer,closeWord,dormantRootWord,DormantSpec.word,extendedWord] using F_close_root (dormantRootWord outer fs x bs)

#print axioms rootViewReset_sound
#print axioms rootViewClose_sound
end H013Separator
