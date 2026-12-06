import H013ScalarStable

namespace H013Separator
open Mode

private theorem startB_signature_pos {k L U t} (h : Path k ⟨D,L,U⟩ t)
    (hk : 0<k) : Path k ⟨B,L,U⟩ t := by
  cases h with
  | nil => omega
  | cons hs hr => exact .cons hs hr

/-- Follow the exact failed F request through any outer extended
network. At its local transient (not the far bottom), activation takes
place and the output is a stable extended frame over the updated tail.
All pending continuation tokens retain their original frame kinds. -/
theorem extended_activation_signature (frames : List ExtendedFrame) (bs : List Bool)
    (d : ActivationKind) (U : List Nat) {k L M}
    (hp : 0<bs.length) (hbad : 2^bs.length≤bval bs+2*extendedDemand frames 1)
    (ht : FIter d.demand k L M) (hi : GoodWord L) :
    ∃ (ts : List ExtendedToken) (K : Nat), ts=exceptionSignature frames bs ∧
      0<K ∧ Path K ⟨D,extendedWord frames (1::bitsL bs++d.delimiter++L),U⟩
        (activationState d bs M ((ts.map ExtendedToken.word).flatten++U)) := by
  have hg := d.good hi
  obtain ⟨ts,ds,j,q,hkind,hl,hpar,hmax,hq,hdesc⟩ :=
    extended_descent_signature frames bs (d.delimiter++L) U hg hbad
  obtain ⟨i,hip,hact⟩ := activation_saturated d ds (by omega) hmax ht hi
  have hgood : GoodWord (1::bitsL ds++d.delimiter++L) :=
    good_one (by simpa [List.append_assoc] using good_append (bits_good ds) hg)
  let V := (ts.map ExtendedToken.word).flatten++U
  have hp0 := (hact.sound (inv_D _ hgood) V).2
  have heq : activationState d ds M V=activationState d bs M V := by
    simp [activationState,ActivationKind.frame,hpar,hl]
  have hpath : Path i ⟨D,1::bitsL ds++d.delimiter++L,V⟩ (activationState d bs M V) := by
    by_cases h : bval ds%2=0
    · have h' : bval bs%2=0 := by omega
      simpa [offer,activationState,h,h',ActivationKind.frame,hl] using hp0
    · have h' : bval bs%2≠0 := by omega
      simpa [offer,activationState,h,h',ActivationKind.frame,hl] using hp0
  have hpath' : Path i ⟨q,1::bitsL ds++d.delimiter++L,V⟩ (activationState d bs M V) := by
    rcases hq with rfl|rfl
    · exact hpath
    · exact startB_signature_pos hpath hip
  have hpath'' : Path i ⟨q,1::bitsL ds++(d.delimiter++L),V⟩ (activationState d bs M V) := by
    simpa [List.append_assoc] using hpath'
  exact ⟨ts,j+i,hkind,by omega,by simpa [V,List.append_assoc] using path_append hdesc hpath''⟩


/-- The activation frame has zero phase. Its width and kind depend
only on the local register width, its parity and delimiter. -/
def ActivationKind.token (d : ActivationKind) (w : Nat) (odd : Bool) : ExtendedToken :=
  if odd then
    match d with
    | .bare => if w≤1 then .second else .counter (w-2)
    | .one => .sealed (w-1)
    | .two => .counter (w-1)
  else
    match d with
    | .bare => .counter (w-1)
    | .one => .sealed w
    | .two => .counter w

theorem ActivationKind.frame_token (d : ActivationKind) (bs : List Bool) (hw : 0<bs.length) :
    d.frame bs=(d.token bs.length (bval bs%2!=0)).restoreFrame := by
  cases bs with
  | nil => simp at hw
  | cons b bs =>
    cases b <;> cases d <;> simp [ActivationKind.frame,ActivationKind.token,ActivationKind.evenFrame,
      ActivationKind.oddFrame,ExtendedToken.restoreFrame,bval]
    · cases bs <;> rfl

structure DormantView where
  localNet : NetView
  d : ActivationKind
  odd : Bool
  tailNet : NetView
  deriving DecidableEq, Repr

def dormantView (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) : DormantView :=
  ⟨netView outer x.bits,x.d,bval x.bits%2!=0,netView fs bs⟩

def DormantView.activate (v : DormantView) : NetView :=
  (v.tailNet.advance v.d.demand).push (v.d.token v.localNet.width v.odd)

def DormantView.frontier (v : DormantView) : RecoveryMode :=
  if v.odd then .e else .c0

theorem dormant_activate_view (x : DormantSpec) (outer fs : List ExtendedFrame)
    (bs : List Bool) (T U : List Nat) (hT : GoodWord T)
    (hw : 0<x.bits.length)
    (hbad : 2^x.bits.length≤bval x.bits+2*extendedDemand outer 1)
    (hf : x.d.demand<extendedSize fs bs) :
    ∃ (gs : List ExtendedFrame) (cs : List Bool) (K : Nat),
      cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      netView gs cs=(dormantView outer fs x bs).activate ∧
      0<K ∧
      Path K ⟨D,extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T)))),U⟩
        (offer (recoveryState x.frontier (extendedWord gs (1::(bitsL cs++T))))
          (((exceptionSignature outer x.bits).map ExtendedToken.word).flatten++U)) := by
  have hsafe := (extendedSafeLimit_iff fs bs x.d.demand).2
    (by unfold extendedSize at hf; omega)
  obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ := extended_binary_range fs x.d.demand bs T hT hsafe
  let L := extendedWord fs (1::(bitsL bs++T))
  let M := extendedWord us (1::(bitsL cs++T))
  have hg : GoodWord L := extended_good fs (good_one (good_append (bits_good bs) hT))
  obtain ⟨ts,j,hsig,hpos,hpath⟩ := extended_activation_signature outer x.bits x.d U hw hbad ht hg
  refine ⟨x.d.frame x.bits::us,cs,j,hl,by omega,?_,hpos,?_⟩
  · rw [x.d.frame_token _ hw,netView_push,hu.netView_eq hl hv]
    rfl
  · have hword : extendedWord [x.d.frame x.bits] M = extendedWord (x.d.frame x.bits::us) (1::(bitsL cs++T)) := by
      cases x.d.frame x.bits <;> rfl
    rw [show M = extendedWord us (1::(bitsL cs++T)) by rfl] at hword
    by_cases he : bval x.bits%2=0
    · simpa [DormantSpec.word,DormantSpec.frontier,activationState,recoveryState,
        he,offer,L,M,List.append_assoc,hword,hsig] using hpath
    · simpa [DormantSpec.word,DormantSpec.frontier,activationState,recoveryState,
        he,offer,L,M,List.append_assoc,hword,hsig] using hpath

/-- All dormant safe restorations have the same scalar local update
as ordinary F; the distant tail and activation specification do not change. -/
theorem dormant_view_token (t : ExtendedToken) (outer fs : List ExtendedFrame)
    (x : DormantSpec) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : t=.first → 1<extendedSize outer x.bits) :
    ∃ gs ys K, ys.length=x.bits.length ∧ bval ys%2=bval x.bits%2 ∧
      netView gs ys=(netView outer x.bits).fNext t ∧
      Feed K ((RecoveryShape.dormant outer x fs bs).state T) t.word
        ((RecoveryShape.dormant gs ⟨x.d,ys⟩ fs bs).state T) := by
  let W := extendedWord fs (1::(bitsL bs++T))
  have hg : GoodWord W := extended_good fs (good_one (good_append (bits_good bs) hT))
  obtain ⟨gs,ys,K,hl,hpar,hview,hfeed⟩ :=
    F_view_token t outer x.bits (x.d.delimiter++W) (x.d.good hg) hfit
  exact ⟨gs,ys,K,hl,hpar,hview,by simpa [RecoveryShape.state,DormantSpec.word,W,List.append_assoc] using hfeed⟩

#print axioms extended_activation_signature
#print axioms ActivationKind.frame_token
#print axioms dormant_activate_view
#print axioms dormant_view_token
end H013Separator
