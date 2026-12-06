import H013DormantCreation

namespace H013Separator
open Mode

/-- Stable and one-delayed-activation recovery frontiers. Ordinary
outer frames over a transient are kept separate from the far-bottom
stable suffix. No assumption on their depth or phases is made. -/
inductive RecoveryShape where
  | stable (q : RecoveryMode) (fs : List ExtendedFrame) (bs : List Bool)
  | dormant (outer : List ExtendedFrame) (x : DormantSpec)
      (fs : List ExtendedFrame) (bs : List Bool)

def RecoveryShape.state (s : RecoveryShape) (T : List Nat) : State :=
  match s with
  | .stable q fs bs => recoveryState q (extendedWord fs (1::(bitsL bs++T)))
  | .dormant outer x fs bs =>
    ⟨F,extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T)))),[]⟩

def RecoveryShape.budget (s : RecoveryShape) : Nat :=
  match s with
  | .stable _ fs bs => min (extendedSize fs bs) (freshReserve fs bs)
  | .dormant outer x fs bs => x.outerBudget outer fs bs

def RecoveryShape.valid : RecoveryShape → Prop
  | .stable _ _ bs => 0<bs.length ∧ bval bs%2=0
  | .dormant _ x _ bs => 0<bs.length ∧ bval bs%2=0 ∧ 0<x.bits.length

theorem recoveryState_inv (q : RecoveryMode) {W : List Nat} (hg : GoodWord W) :
    Inv (recoveryState q W) := by
  cases q <;> simp only [recoveryState,Inv]
  · exact ⟨by simp,fun d hd => hg d (List.mem_of_mem_tail hd)⟩
  all_goals exact ⟨by simp,hg⟩

theorem RecoveryShape.inv (s : RecoveryShape) (T : List Nat) (hT : GoodWord T) :
    Inv (s.state T) := by
  cases s with
  | stable q fs bs =>
    exact recoveryState_inv q (extended_good fs (good_one (good_append (bits_good bs) hT)))
  | dormant outer x fs bs =>
    exact ⟨by simp [RecoveryShape.state],extended_good outer
      (x.word_good (extended_good fs (good_one (good_append (bits_good bs) hT))))⟩

theorem RecoveryShape.frontier (s : RecoveryShape) (T : List Nat) :
    Frontier (s.state T) := by
  cases s with
  | stable q fs bs => cases q <;> simp [RecoveryShape.state,recoveryState,Frontier]
  | dormant outer x fs bs => simp [RecoveryShape.state,Frontier]

theorem RecoveryShape.notA (s : RecoveryShape) (T : List Nat) : (s.state T).q≠A := by
  cases s with
  | stable q fs bs => cases q <;> simp [RecoveryShape.state,recoveryState]
  | dormant outer x fs bs => simp [RecoveryShape.state]

theorem stable_F_token (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T)
    (hfit : 0<t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))) :
    ∃ gs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))≤
        min (extendedSize gs cs) (freshReserve gs cs) ∧
      Feed K ⟨F,extendedWord fs (1::(bitsL bs++T)),[]⟩ t.word
        ⟨F,extendedWord gs (1::(bitsL cs++T)),[]⟩ := by
  have h1 := t.kind.reserve_mono (Nat.min_le_left (extendedSize fs bs) (freshReserve fs bs))
  have h2 := t.kind.reserve_mono (Nat.min_le_right (extendedSize fs bs) (freshReserve fs bs))
  have H := fRecoverySize_ge_reserve [t] (extendedSize fs bs)
  rw [tokenReserve_cons] at H
  change t.kind.reserve (extendedSize fs bs)≤_ at H
  obtain ⟨gs,cs,k,hl,hp,hs,hr,hfeed⟩ := F_recover_tokens_fresh [t] fs bs T hT
    (by omega)
  refine ⟨gs,cs,k,hl,hp,?_ ,by simpa using hfeed⟩
  rw [hs,hr,tokenReserve_cons]
  change _≤min _ (t.kind.reserve (freshReserve fs bs))
  exact Nat.le_min.mpr ⟨Nat.le_trans h1 H,h2⟩

private theorem stable_F2_bridge (b : F2Bridge) (fs : List ExtendedFrame) (bs : List Bool)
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

/-- Every single recovery token at a stable frontier preserves the
pessimistic resource, regardless of which of the four modes it enters.
The result is stable or one dormant activation. -/
theorem stable_recovery_step (q : RecoveryMode) (fs : List ExtendedFrame) (bs : List Bool)
    (t : ExtendedToken) (T : List Nat) (hT : GoodWord T)
    (hw : 0<bs.length) (hb : bval bs%2=0)
    (hfit : 0<t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))) :
    ∃ (s : RecoveryShape) (K : Nat), s.valid ∧
      t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))≤s.budget ∧
      Feed K ((RecoveryShape.stable q fs bs).state T) t.word (s.state T) := by
  let L := extendedWord fs (1::(bitsL bs++T))
  have hg : GoodWord L := extended_good fs (good_one (good_append (bits_good bs) hT))
  cases q with
  | c0 =>
    have h1 := t.kind.reserve_mono (Nat.min_le_left (extendedSize fs bs) (freshReserve fs bs))
    have h2 := t.kind.reserve_mono (Nat.min_le_right (extendedSize fs bs) (freshReserve fs bs))
    obtain ⟨gs,cs,k,hl,hp,hs,hr,hfeed⟩ := C0_extended_token t fs bs T hT hw hb
      (by omega)
    exact ⟨.stable t.c0Mode gs cs,k,⟨by omega,hp⟩,
      Nat.le_min.mpr ⟨Nat.le_trans h1 hs,Nat.le_trans h2 hr⟩,hfeed⟩
  | e =>
    obtain ⟨k,hk,hx,hfeed⟩ := E_dormant_create t L hg
    exact ⟨.dormant [] t.eDormant fs bs,k,⟨hw,hb,hx⟩,E_dormant_budget t fs bs hfit,hfeed⟩
  | f2 =>
    cases t with
    | counter n =>
      obtain ⟨gs,k,hs,hfeed⟩ := stable_F2_bridge (.counter n) fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,hs,hfeed⟩
    | second =>
      obtain ⟨gs,k,hs,hfeed⟩ := stable_F2_bridge .second fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,hs,hfeed⟩
    | first =>
      obtain ⟨gs,k,hs,hfeed⟩ := stable_F2_bridge .first fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,hs,hfeed⟩
    | sealed n =>
      exact ⟨.dormant [] (f2SealDormant n) fs bs,13+6*n,⟨hw,hb,by simp [f2SealDormant]⟩,
        F2_seal_budget n fs bs,F2_seal_dormant n L hg⟩
    | pass =>
      exact ⟨.dormant [] f2PassDormant fs bs,23,⟨hw,hb,by decide⟩,
        F2_pass_budget fs bs,F2_pass_dormant L hg⟩
  | f =>
    obtain ⟨gs,cs,k,hl,hp,hs,hfeed⟩ := stable_F_token t fs bs T hT hfit
    exact ⟨.stable .f gs cs,k,⟨by omega,by omega⟩,hs,hfeed⟩

theorem recovery_feed_path {s v : RecoveryShape} {T W : List Nat} {k : Nat}
    (hT : GoodWord T) (h : Feed k (s.state T) W (v.state T)) (U : List Nat) :
    Path k (offer (s.state T) (W++U)) (offer (v.state T) U) := by
  have hi := s.inv T hT
  have H := h.sound hi (s.notA T) (Or.inl (s.frontier T))
  have H' := (H.sound (offer_inv _ W hi (s.notA T)) U).2
  simpa only [offer_append] using H'

/-- The non-first tokens at dormant F merely install an ordinary
outer frame, without accessing the deferred tail. -/
def ExtendedToken.restoreFrame : ExtendedToken → ExtendedFrame
  | .counter n => .counter (List.replicate n false)
  | .sealed n => .sealed (List.replicate n false)
  | .first | .second => .double
  | .pass => .pass

theorem ExtendedToken.restore_kind (t : ExtendedToken) :
    t.restoreFrame.kind=t.kind := by
  cases t <;> simp [ExtendedToken.restoreFrame,ExtendedFrame.kind,ExtendedToken.kind]

theorem dormant_nonfirst_step (t : ExtendedToken) (outer fs : List ExtendedFrame)
    (x : DormantSpec) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (ht : t≠.first) :
    ∃ K, Feed K ((RecoveryShape.dormant outer x fs bs).state T) t.word
      ((RecoveryShape.dormant (t.restoreFrame::outer) x fs bs).state T) := by
  let W := extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T))))
  have hg : GoodWord W := extended_good outer
    (x.word_good (extended_good fs (good_one (good_append (bits_good bs) hT))))
  cases t with
  | first => exact False.elim (ht rfl)
  | counter n => exact ⟨_,F_token_counter n W hg⟩
  | sealed n => exact ⟨_,F_token_sealed n W hg⟩
  | second => exact ⟨_,F_token_second W hg⟩
  | pass => exact ⟨_,F_token_pass W hg⟩

#print axioms stable_recovery_step
#print axioms dormant_nonfirst_step
end H013Separator
