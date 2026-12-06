import H013NetView

namespace H013Separator
open Mode

def NetView.c0Next (v : NetView) (t : ExtendedToken) : NetView :=
  let u := v.advance 1
  match t with
  | .counter _ | .second => u.push t
  | .first => u
  | .sealed n => u.pad (n+1)
  | .pass => u.pad 0

def NetView.fNext (v : NetView) (t : ExtendedToken) : NetView :=
  if t=.first then (v.advance 1).push t else v.push t

/-- Stable C0 is an exact deterministic view update, including the
sealed and pass transitions where the old outermost frame is padded. -/
theorem C0_view_token (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hw : 0<bs.length) (hb : bval bs%2=0)
    (hfit : 1<extendedSize fs bs) :
    ∃ gs cs K, 0<cs.length ∧ bval cs%2=0 ∧
      netView gs cs=(netView fs bs).c0Next t ∧
      Feed K (recoveryState .c0 (extendedWord fs (1::(bitsL bs++T)))) t.word
        (recoveryState t.c0Mode (extendedWord gs (1::(bitsL cs++T)))) := by
  have hsafe := (extendedSafeLimit_iff fs bs 1).2 (by unfold extendedSize at hfit; omega)
  obtain ⟨us,ds,k,hu,hl,hv,ht⟩ := extended_half_once fs bs T hT hsafe
  have hview := hu.netView_eq hl hv
  have hd : 0<ds.length := by omega
  have he : bval ds%2=0 := by omega
  have hg := extended_half_good fs (good_append (bits_good bs) hT)
  let M := extendedWord us (1::(bitsL ds++T))
  have hm : 1::M.tail=M := (extended_head_one us (bitsL ds++T)).symm
  cases t with
  | counter n =>
    let gs := ExtendedFrame.counter (List.replicate n false)::us
    refine ⟨gs,ds,13+6*(n+1)+k,hd,he,?_,?_⟩
    · change netView ((ExtendedToken.counter n).restoreFrame::us) ds=_
      rw [netView_push,hview]; rfl
    · have H := C0_recover_ones (n+1) ht.tail hg
      rw [show 0::1::(extendedWord us (1::(bitsL ds++T))).tail=0::M from congrArg (List.cons 0) hm] at H
      simpa only [recoveryState,ExtendedToken.c0Mode,counter_token_word,gs,extendedWord,
        counterBlock_zero_word,List.tail_cons,M] using H
  | second =>
    have H := C0_recover_ones 0 ht.tail hg
    refine ⟨.double::us,ds,13+6*0+k,hd,he,?_,?_⟩
    · change netView (ExtendedToken.second.restoreFrame::us) ds=_
      rw [netView_push,hview]; rfl
    · simpa [recoveryState,ExtendedToken.c0Mode,ExtendedToken.word,pairs,extendedWord,M,hm] using H
  | first =>
    have H := C0_recover_first ht.tail hg
    refine ⟨us,ds,11+k,hd,he,hview,?_⟩
    simpa [recoveryState,ExtendedToken.c0Mode,ExtendedToken.word,M,hm] using H
  | sealed n =>
    have H := C0_recover_sealed n ht.tail hg
    have hl' := padBottom_length (n+1) us ds
    refine ⟨padFrames (n+1) us,padBottom (n+1) us ds,18+6*n+k,
      by omega,padBottom_even (n+1) us ds he,?_,?_⟩
    · rw [netView_pad _ _ _ hd he,hview]; rfl
    · simpa only [recoveryState,ExtendedToken.c0Mode,pad_word,List.tail_cons] using H
  | pass =>
    have H := C0_recover_pass ht.tail hg
    have hl' := padBottom_length 0 us ds
    refine ⟨padFrames 0 us,padBottom 0 us ds,19+k,by omega,padBottom_even 0 us ds he,?_,?_⟩
    · rw [netView_pad _ _ _ hd he,hview]; rfl
    · simpa [recoveryState,ExtendedToken.c0Mode,pad_word,List.replicate_succ] using H

theorem F_view_token (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hfit : t=.first → 1<extendedSize fs bs) :
    ∃ gs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      netView gs cs=(netView fs bs).fNext t ∧
      Feed K ⟨F,extendedWord fs (1::(bitsL bs++T)),[]⟩ t.word
        ⟨F,extendedWord gs (1::(bitsL cs++T)),[]⟩ := by
  let L := extendedWord fs (1::(bitsL bs++T))
  have hg := extended_good fs (good_one (good_append (bits_good bs) hT))
  cases t with
  | counter n =>
    refine ⟨.counter (List.replicate n false)::fs,bs,7+6*(n+1),rfl,rfl,?_,?_⟩
    · simpa [NetView.fNext,ExtendedToken.restoreFrame] using netView_push (.counter n) fs bs
    · simpa [extendedWord,L] using F_token_counter n L hg
  | sealed n =>
    refine ⟨.sealed (List.replicate n false)::fs,bs,10+6*n,rfl,rfl,?_,?_⟩
    · simpa [NetView.fNext,ExtendedToken.restoreFrame] using netView_push (.sealed n) fs bs
    · simpa [extendedWord,L] using F_token_sealed n L hg
  | pass =>
    refine ⟨.pass::fs,bs,20,rfl,rfl,?_,?_⟩
    · simpa [NetView.fNext,ExtendedToken.restoreFrame] using netView_push .pass fs bs
    · simpa [extendedWord,L] using F_token_pass L hg
  | second =>
    refine ⟨.double::fs,bs,7,rfl,rfl,?_,?_⟩
    · simpa [NetView.fNext,ExtendedToken.restoreFrame] using netView_push .second fs bs
    · simpa [extendedWord,L] using F_token_second L hg
  | first =>
    have hsafe := (extendedSafeLimit_iff fs bs 1).2 (by have H := hfit rfl; unfold extendedSize at H; omega)
    obtain ⟨us,cs,k,hu,hl,hv,hk,hiter⟩ := extended_binary_range fs 1 bs T hT hsafe
    refine ⟨.double::us,cs,16+k,hl,by omega,?_,?_⟩
    · change netView (ExtendedToken.first.restoreFrame::us) cs=_
      rw [netView_push,hu.netView_eq hl hv]
      rfl
    · simpa [extendedWord,L,ExtendedToken.word] using F_pair_prepend hiter.one hg

theorem F2_view_bridge (t : F2Bridge) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) :
    ∃ K, netView (t.frame::fs) bs=(netView fs bs).push
      (match t with | .counter n => .sealed (n+1) | .second => .sealed 0 | .first => .pass) ∧
      Feed K ⟨F,extendedWord fs (1::(bitsL bs++T)),[2]⟩ t.extToken.word
        ⟨F,extendedWord (t.frame::fs) (1::(bitsL bs++T)),[]⟩ := by
  let L := extendedWord fs (1::(bitsL bs++T))
  have hg := extended_good fs (good_one (good_append (bits_good bs) hT))
  cases t with
  | counter n =>
    refine ⟨10+6*(n+1),?_,?_⟩
    · exact netView_push (.sealed (n+1)) fs bs
    · rw [F2Bridge.ext_word]
      simpa [F2Bridge.frame,F2Bridge.word,extendedWord,sealBlock_zero_word,L,pairs] using F2_recover_ones (n+1) L hg
  | second =>
    refine ⟨10,netView_push (.sealed 0) fs bs,?_⟩
    rw [F2Bridge.ext_word]
    simpa [F2Bridge.frame,F2Bridge.word,extendedWord,sealBlock_zero_word,L,pairs,sealBlock] using F2_recover_ones 0 L hg
  | first =>
    refine ⟨20,netView_push .pass fs bs,?_⟩
    rw [F2Bridge.ext_word]
    simpa [F2Bridge.frame,F2Bridge.word,extendedWord,L] using F2_recover_first L hg

#print axioms C0_view_token
#print axioms F_view_token
#print axioms F2_view_bridge
end H013Separator
