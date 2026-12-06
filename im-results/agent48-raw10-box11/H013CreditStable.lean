import H013CreditCreation

namespace H013Separator
open Mode

theorem C0_extended_credit_token (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hw : 0<bs.length) (hb : bval bs%2=0)
    (hfit : 0<t.kind.reserve (extendedSize fs bs)) :
    ∃ gs cs K, bs.length≤cs.length ∧ bval cs%2=0 ∧
      t.kind.reserve (extendedSize fs bs)≤extendedSize gs cs ∧
      t.kind.reserve (freshReserve fs bs)≤freshReserve gs cs ∧
      (t=.first ∨ t=.pass → 2*(t.kind.reserve (extendedSize fs bs))≤extendedSize gs cs+1 ∧
        2*(t.kind.reserve (freshReserve fs bs))≤freshReserve gs cs+1) ∧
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
    refine ⟨gs,ds,13+6*(n+1)+k,by omega,he,?_,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve,gs,hc]
      rw [show extendedSize fs bs-1=extendedSize us ds by omega] <;> exact Nat.le_refl _
    · simp only [ExtendedToken.kind,FrameKind.reserve,gs,freshReserve_cons,
        ExtendedFrame.kind,List.length_replicate,hr]
      exact Nat.le_refl _
    · simp
    · have H := C0_recover_ones (n+1) ht.tail hg
      rw [show 0::1::(extendedWord us (1::(bitsL ds++T))).tail=0::M from congrArg (List.cons 0) hm] at H
      simpa only [recoveryState,ExtendedToken.c0Mode,counter_token_word,gs,extendedWord,
        counterBlock_zero_word,List.tail_cons,M] using H
  | second =>
    have H := C0_recover_ones 0 ht.tail hg
    have hc := extendedSize_double us ds
    refine ⟨.double::us,ds,13+6*0+k,by omega,he,?_,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve,hc]; omega
    · simp only [ExtendedToken.kind,FrameKind.reserve,freshReserve_cons,ExtendedFrame.kind,hr]
      exact Nat.le_refl _
    · simp
    · simpa [recoveryState,ExtendedToken.c0Mode,ExtendedToken.word,pairs,extendedWord,M,hm] using H
  | first =>
    have H := C0_recover_first ht.tail hg
    refine ⟨us,ds,11+k,by omega,he,?_,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve]; omega
    · simp only [ExtendedToken.kind,FrameKind.reserve,hr]; omega
    · intro _
      simp only [ExtendedToken.kind,FrameKind.reserve,hr]
      omega
    · simpa [recoveryState,ExtendedToken.c0Mode,ExtendedToken.word,M,hm] using H
  | sealed n =>
    have H := C0_recover_sealed n ht.tail hg
    have hc := pad_size_ge (n+1) us ds hd he
    have hp := pad_fresh_ge (n+1) us ds hd
    have hl' := padBottom_length (n+1) us ds
    have hb' := padBottom_even (n+1) us ds he
    refine ⟨padFrames (n+1) us,padBottom (n+1) us ds,18+6*n+k,
      by omega,hb',?_,?_,?_,?_⟩
    · simp only [ExtendedToken.kind,FrameKind.reserve]
      rw [show extendedSize fs bs-1=extendedSize us ds by omega]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^n≤2^(n+1) by rw [Nat.pow_succ]; omega)) hc
    · simp only [ExtendedToken.kind,FrameKind.reserve]
      rw [← hr]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^n≤2^(n+1) by rw [Nat.pow_succ]; omega))
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hp)
    · simp
    · simpa only [recoveryState,ExtendedToken.c0Mode,pad_word,List.tail_cons] using H
  | pass =>
    have H := C0_recover_pass ht.tail hg
    have hc := pad_size_ge 0 us ds hd he
    have hp := pad_fresh_ge 0 us ds hd
    have hl' := padBottom_length 0 us ds
    refine ⟨padFrames 0 us,padBottom 0 us ds,19+k,by omega,
      padBottom_even 0 us ds he,?_,?_,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul] at hc
      simp only [ExtendedToken.kind,FrameKind.reserve]
      omega
    · simp only [Nat.pow_zero,Nat.one_mul,hr] at hp
      simp only [ExtendedToken.kind,FrameKind.reserve]
      omega
    · intro _
      have h1 := pad_size_twice_sub_one us ds hd he
      have h2 := pad_fresh_twice_sub_one us ds hd
      simp only [ExtendedToken.kind,FrameKind.reserve]
      omega
    · simpa [recoveryState,ExtendedToken.c0Mode,pad_word,List.replicate_succ] using H

private theorem credit_F2_bridge (b : F2Bridge) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) :
    ∃ gs K, b.extToken.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))≤
        min (extendedSize gs bs) (freshReserve gs bs) ∧
      Feed K ⟨F,extendedWord fs (1::(bitsL bs++T)),[2]⟩ b.extToken.word
        ⟨F,extendedWord gs (1::(bitsL bs++T)),[]⟩ := by
  obtain ⟨gs,k,hs,hr,hfeed⟩ := F2_recover_bridge_fresh b fs bs T hT
  refine ⟨gs,k,?_,by rw [F2Bridge.ext_word]; exact hfeed⟩
  exact Nat.le_min.mpr ⟨
    Nat.le_trans (b.extToken.kind.reserve_mono (Nat.min_le_left _ _))
      (hs ▸ b.reserve_le_scale (extendedSize fs bs)),
    Nat.le_trans (b.extToken.kind.reserve_mono (Nat.min_le_right _ _)) hr⟩

theorem stable_recovery_step_credit (q : RecoveryMode) (fs : List ExtendedFrame) (bs : List Bool)
    (t : ExtendedToken) (T : List Nat) (hT : GoodWord T)
    (hw : 0<bs.length) (hb : bval bs%2=0)
    (c : Nat) (hc : (RecoveryShape.stable q fs bs).credit c)
    (hfit : 0<t.kind.reserve c) :
    ∃ (s : RecoveryShape) (K : Nat), s.valid ∧ s.powered ∧
      s.credit (t.kind.reserve c) ∧
      Feed K ((RecoveryShape.stable q fs bs).state T) t.word (s.state T) := by
  let L := extendedWord fs (1::(bitsL bs++T))
  have hg : GoodWord L := extended_good fs (good_one (good_append (bits_good bs) hT))
  cases q with
  | c0 =>
    have h1 := t.kind.reserve_mono (Nat.le_trans hc.1 (Nat.min_le_left (extendedSize fs bs) (freshReserve fs bs)))
    have h2 := t.kind.reserve_mono (Nat.le_trans hc.1 (Nat.min_le_right (extendedSize fs bs) (freshReserve fs bs)))
    obtain ⟨gs,cs,k,hl,hp,hs,hr,hstrong,hfeed⟩ := C0_extended_credit_token t fs bs T hT hw hb
      (by omega)
    refine ⟨.stable t.c0Mode gs cs,k,⟨by omega,hp⟩,trivial,?_,hfeed⟩
    refine ⟨Nat.le_min.mpr ⟨Nat.le_trans h1 hs,Nat.le_trans h2 hr⟩,?_⟩
    intro ht
    have H : t=.first ∨ t=.pass := by
      cases t <;> simp [ExtendedToken.c0Mode] at ht ⊢
    obtain ⟨H1,H2⟩ := hstrong H
    change 2*t.kind.reserve c≤min (extendedSize gs cs) (freshReserve gs cs)+1
    omega
  | e =>
    obtain ⟨k,hk,hx,hfeed⟩ := E_dormant_create t L hg
    exact ⟨.dormant [] t.eDormant fs bs,k,⟨hw,hb,hx⟩,eDormant_dyadic t,E_dormant_credit t fs bs c (frame_reserve_pos_ge_two t.kind hfit) (by have H := hc.2 (Or.inl rfl); omega),hfeed⟩
  | f2 =>
    have hc2 : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs) := by
      have H := hc.2 (Or.inr rfl)
      omega
    have hcr := t.kind.reserve_mono hc.1
    cases t with
    | counter n =>
      obtain ⟨gs,k,hs,hfeed⟩ := credit_F2_bridge (.counter n) fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,⟨Nat.le_trans hcr hs,by simp⟩,hfeed⟩
    | second =>
      obtain ⟨gs,k,hs,hfeed⟩ := credit_F2_bridge .second fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,⟨Nat.le_trans hcr hs,by simp⟩,hfeed⟩
    | first =>
      obtain ⟨gs,k,hs,hfeed⟩ := credit_F2_bridge .first fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,⟨Nat.le_trans hcr hs,by simp⟩,hfeed⟩
    | sealed n =>
      exact ⟨.dormant [] (f2SealDormant n) fs bs,13+6*n,⟨hw,hb,by simp [f2SealDormant]⟩,f2Seal_dyadic n,
        F2_seal_credit n fs bs c (frame_reserve_pos_ge_two _ hfit) hc2,F2_seal_dormant n L hg⟩
    | pass =>
      exact ⟨.dormant [] f2PassDormant fs bs,23,⟨hw,hb,by decide⟩,f2Pass_dyadic,
        F2_pass_credit fs bs c (frame_reserve_pos_ge_two _ hfit) hc2,F2_pass_dormant L hg⟩
  | f =>
    have hcr := t.kind.reserve_mono hc.1
    obtain ⟨gs,cs,k,hl,hp,hs,hfeed⟩ := stable_F_token t fs bs T hT (by omega)
    exact ⟨.stable .f gs cs,k,⟨by omega,by omega⟩,trivial,⟨Nat.le_trans hcr hs,by simp⟩,hfeed⟩


#print axioms C0_extended_credit_token
#print axioms stable_recovery_step_credit
end H013Separator
