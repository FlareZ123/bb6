import H013HalfPadding

namespace H013Separator
open Mode

inductive RecoveryMode where
  | c0 | e | f2 | f
  deriving DecidableEq, Repr

def recoveryState (q : RecoveryMode) (W : List Nat) : State :=
  match q with
  | .c0 => ⟨C,W.tail,[0]⟩
  | .e => ⟨E,W,[]⟩
  | .f2 => ⟨F,W,[2]⟩
  | .f => ⟨F,W,[]⟩

def ExtendedToken.c0Mode : ExtendedToken → RecoveryMode
  | .first => .f2
  | .pass => .e
  | _ => .c0

theorem counter_token_word (n : Nat) :
    (ExtendedToken.counter n).word=pairs 1 1 (n+2)++[0] := by
  have H := CMixToken.ext_word (CMixToken.counter n)
  exact H

theorem frame_reserve_pos_ge_two (f : FrameKind) {s : Nat}
    (h : 0<f.reserve s) : 2≤s := by
  by_cases hn : 2≤s
  · exact hn
  · have hs : s=0 ∨ s=1 := by omega
    rcases hs with rfl|rfl <;> cases f <;> simp [FrameKind.reserve] at h

/-- All five recovery tokens at C0, over *arbitrary* stable F frames.
In addition to a trace, both the actual capacity and the structural
reserve are bounded below by the same pessimistic token transform.
This closes the C0-to-E pass transition without a pure C-chain premise. -/
theorem C0_extended_token (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hw : 0<bs.length) (hb : bval bs%2=0)
    (hfit : 0<t.kind.reserve (extendedSize fs bs)) :
    ∃ gs cs K, bs.length≤cs.length ∧ bval cs%2=0 ∧
      t.kind.reserve (extendedSize fs bs)≤extendedSize gs cs ∧
      t.kind.reserve (freshReserve fs bs)≤freshReserve gs cs ∧
      Feed K (recoveryState .c0 (extendedWord fs (1::(bitsL bs++T)))) t.word
        (recoveryState t.c0Mode (extendedWord gs (1::(bitsL cs++T)))) := by
  have hf := frame_reserve_pos_ge_two t.kind hfit
  have hsafe := (extendedSafeLimit_iff fs bs 1).2 (by unfold extendedSize at hf; omega)
  obtain ⟨us,ds,k,hu,hl,hv,ht⟩ := extended_half_once fs bs T hT hsafe
  have hsub := hu.capacity_sub hl hv
  have hsize : extendedSize us ds+1=extendedSize fs bs := by
    unfold extendedSize
    omega
  have hr := hu.freshReserve_eq hl
  have hd : 0<ds.length := by omega
  have he : bval ds%2=0 := by omega
  have hg := extended_half_good fs (good_append (bits_good bs) hT)
  let M := extendedWord us (1::(bitsL ds++T))
  have hm : 1::M.tail=M := (extended_head_one us (bitsL ds++T)).symm
  cases t with
  | counter n =>
    let gs := ExtendedFrame.counter (List.replicate n false)::us
    have hc := extendedSize_counter (List.replicate n false) us ds
    simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hc
    refine ⟨gs,ds,13+6*(n+1)+k,by omega,he,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve,gs,hc]
      rw [show extendedSize fs bs-1=extendedSize us ds by omega] <;> exact Nat.le_refl _
    · simp only [ExtendedToken.kind,FrameKind.reserve,gs,freshReserve_cons,
        ExtendedFrame.kind,List.length_replicate,hr]
      exact Nat.le_refl _
    · have H := C0_recover_ones (n+1) ht.tail hg
      rw [show 0::1::(extendedWord us (1::(bitsL ds++T))).tail=0::M from congrArg (List.cons 0) hm] at H
      simpa only [recoveryState,ExtendedToken.c0Mode,counter_token_word,gs,extendedWord,
        counterBlock_zero_word,List.tail_cons,M] using H
  | second =>
    have H := C0_recover_ones 0 ht.tail hg
    have hc := extendedSize_double us ds
    refine ⟨.double::us,ds,13+6*0+k,by omega,he,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve,hc]; omega
    · simp only [ExtendedToken.kind,FrameKind.reserve,freshReserve_cons,ExtendedFrame.kind,hr]
      exact Nat.le_refl _
    · simpa [recoveryState,ExtendedToken.c0Mode,ExtendedToken.word,pairs,extendedWord,M,hm] using H
  | first =>
    have H := C0_recover_first ht.tail hg
    refine ⟨us,ds,11+k,by omega,he,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve]; omega
    · simp only [ExtendedToken.kind,FrameKind.reserve,hr]; omega
    · simpa [recoveryState,ExtendedToken.c0Mode,ExtendedToken.word,M,hm] using H
  | sealed n =>
    have H := C0_recover_sealed n ht.tail hg
    have hc := pad_size_ge (n+1) us ds hd he
    have hp := pad_fresh_ge (n+1) us ds hd
    have hl' := padBottom_length (n+1) us ds
    have hb' := padBottom_even (n+1) us ds he
    refine ⟨padFrames (n+1) us,padBottom (n+1) us ds,18+6*n+k,
      by omega,hb',?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve]
      rw [show extendedSize fs bs-1=extendedSize us ds by omega]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^n≤2^(n+1) by rw [Nat.pow_succ]; omega)) hc
    · simp only [ExtendedToken.kind,FrameKind.reserve]
      rw [← hr]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^n≤2^(n+1) by rw [Nat.pow_succ]; omega))
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hp)
    · simpa only [recoveryState,ExtendedToken.c0Mode,pad_word,List.tail_cons] using H
  | pass =>
    have H := C0_recover_pass ht.tail hg
    have hc := pad_size_ge 0 us ds hd he
    have hp := pad_fresh_ge 0 us ds hd
    have hl' := padBottom_length 0 us ds
    refine ⟨padFrames 0 us,padBottom 0 us ds,19+k,by omega,
      padBottom_even 0 us ds he,?_,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul] at hc
      simp only [ExtendedToken.kind,FrameKind.reserve]
      omega
    · simp only [Nat.pow_zero,Nat.one_mul,hr] at hp
      simp only [ExtendedToken.kind,FrameKind.reserve]
      omega
    · simpa [recoveryState,ExtendedToken.c0Mode,pad_word,List.replicate_succ] using H

#print axioms C0_extended_token
end H013Separator
