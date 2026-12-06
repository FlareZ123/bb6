import H013RecoveryStep

namespace H013Separator
open Mode

/-- If a first-child token meets a dormant word, either the requested
ordinary service succeeds, or the transient activates and releases
the exact internal pending tokens. In the exceptional case the
original first-child continuation becomes a second-child token. -/
theorem dormant_first_progress (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (ts : List ExtendedToken) (T U : List Nat) (hT : GoodWord T)
    (hvalid : (RecoveryShape.dormant outer x fs bs).valid)
    (hfit : 0<tokenReserve (.first::ts) (x.outerBudget outer fs bs)) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (K : Nat), 0<K ∧ v.valid ∧
      tokenReserve (.first::ts) (x.outerBudget outer fs bs)≤tokenReserve us v.budget ∧
      Path K (offer ((RecoveryShape.dormant outer x fs bs).state T)
        (((.first::ts : List ExtendedToken).map ExtendedToken.word).flatten++U))
        (offer (v.state T) ((us.map ExtendedToken.word).flatten++U)) := by
  let W := extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T))))
  let V := (ts.map ExtendedToken.word).flatten++U
  have hg : GoodWord W := extended_good outer
    (x.word_good (extended_good fs (good_one (good_append (bits_good bs) hT))))
  have hb : 0<x.outerBudget outer fs bs := by
    by_cases hn : 0<x.outerBudget outer fs bs
    · exact hn
    · have hz : x.outerBudget outer fs bs=0 := by omega
      rw [hz,tokenReserve_zero] at hfit
      omega
  by_cases hf : bval x.bits+2*extendedDemand outer 1<2^x.bits.length
  · obtain ⟨gs,ys,k,hl,hp,hkind,hbudget,hiter⟩ :=
      dormant_ordinary x outer fs bs T hT 1 hf
    let y : DormantSpec := ⟨x.d,ys⟩
    let M := extendedWord gs (y.word (extendedWord fs (1::(bitsL bs++T))))
    have hm : GoodWord M := hiter.good_end hg
    have hfeed : Feed (9+k+7) ⟨F,W,[]⟩ [1,2] ⟨F,1::0::M,[]⟩ :=
      (F12_pair_factor _ W _ (inv_D W hg)).2
        ⟨k,7,⟨F,M,[]⟩,rfl,hiter.one,F_token_second M hm⟩
    let v := RecoveryShape.dormant (.double::gs) y fs bs
    have hpath := recovery_feed_path (s := RecoveryShape.dormant outer x fs bs)
      (v := v) (T := T) hT hfeed V
    refine ⟨v,ts,9+k+7,by omega,?_,?_,?_⟩
    · exact ⟨hvalid.1,hvalid.2.1,by simpa [y,hl] using hvalid.2.2⟩
    · rw [tokenReserve_cons]
      change tokenReserve ts (x.outerBudget outer fs bs/2)≤
        tokenReserve ts (y.outerBudget (.double::gs) fs bs)
      simp [DormantSpec.outerBudget,List.map_cons,ExtendedFrame.kind,
        FrameKind.reserve,reserveCapacity,hkind,y,hbudget]
    · simpa [V,ExtendedToken.word,List.append_assoc] using hpath
  · obtain ⟨gs,cs,more,k,hl,hp,hbudget,hk,hpath⟩ :=
      dormant_activate_budget x outer fs bs T (1::1::0::V) hT hvalid.2.2
        (by omega) hb
    let v := RecoveryShape.stable x.frontier gs cs
    have hstart := F12_enter W V
    have hpath' : Path k ⟨D,W,1::1::0::V⟩
        (offer (v.state T) ((more.map ExtendedToken.word).flatten++1::1::0::V)) := hpath
    have hlen := hvalid.1
    have heven := hvalid.2.1
    refine ⟨v,more++(.second::ts),9+k,by omega,⟨by omega,by omega⟩,?_,?_⟩
    · rw [tokenReserve_cons,tokenReserve_append,tokenReserve_cons]
      change tokenReserve ts (x.outerBudget outer fs bs/2)≤
        tokenReserve ts (tokenReserve more (min (extendedSize gs cs) (freshReserve gs cs))/2)
      rw [hbudget]
      exact Nat.le_refl _
    · simpa [V,W,v,RecoveryShape.state,ExtendedToken.word,List.map_append,List.flatten_append,List.append_assoc]
        using path_append hstart hpath'

theorem Path.zero_eq_of_inv {n s t} (h : Path n s t) (hi : Inv s)
    (hz : n=0) : s=t := by
  cases h with
  | nil => rfl
  | @cons s b t k m hn hp =>
    have hpos := (next_sound s b k hi hn).1
    omega

theorem RecoveryShape.right_length (s : RecoveryShape) (T : List Nat) :
    (s.state T).u.length≤1 := by
  cases s with
  | stable q fs bs => cases q <;> simp [RecoveryShape.state,recoveryState]
  | dormant outer x fs bs => simp [RecoveryShape.state]

theorem ExtendedToken.word_length_ge (t : ExtendedToken) : 2≤t.word.length := by
  cases t <;> simp [ExtendedToken.word,pairs] <;> omega

/-- A token consumption cannot be a zero-clock transition: at least
two right symbols have been offered, but the next frontier has at
most one. This permits induction on the actual remaining halt clock,
even for recovery which expands its pending stack. -/
theorem recovery_feed_positive {s v : RecoveryShape} {T : List Nat}
    (hT : GoodWord T) (t : ExtendedToken) {k : Nat}
    (h : Feed k (s.state T) t.word (v.state T)) : 0<k := by
  by_cases hk : k=0
  · have hp := recovery_feed_path hT h []
    have hp' : Path k (offer (s.state T) t.word) (v.state T) := by
      simpa [offer] using hp
    have hi := offer_inv (s.state T) t.word (s.inv T hT) (s.notA T)
    have he := hp'.zero_eq_of_inv hi hk
    have hl := congrArg (fun q : State => q.u.length) he
    have hv := v.right_length T
    have ht := t.word_length_ge
    simp [offer] at hl
    omega
  · omega

/-- A nonempty well-budgeted recovery stack always has a finite
macro-successor of the same stable/dormant type. It may increase
the pending stack; no termination of recovery is assumed. The
budget is preserved even in the nested first-child overflow case. -/
theorem recovery_progress (s : RecoveryShape) (t : ExtendedToken) (ts : List ExtendedToken)
    (T U : List Nat) (hT : GoodWord T) (hvalid : s.valid)
    (hfit : 0<tokenReserve (t::ts) s.budget) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (K : Nat), 0<K ∧ v.valid ∧
      tokenReserve (t::ts) s.budget≤tokenReserve us v.budget ∧
      Path K (offer (s.state T) (((t::ts).map ExtendedToken.word).flatten++U))
        (offer (v.state T) ((us.map ExtendedToken.word).flatten++U)) := by
  have hp : 0<t.kind.reserve s.budget := by
    by_cases hn : 0<t.kind.reserve s.budget
    · exact hn
    · have hz : t.kind.reserve s.budget=0 := by omega
      rw [tokenReserve_cons,hz,tokenReserve_zero] at hfit
      omega
  cases s with
  | stable q fs bs =>
    obtain ⟨v,k,hv,hres,hfeed⟩ := stable_recovery_step q fs bs t T hT hvalid.1 hvalid.2 hp
    refine ⟨v,ts,k,recovery_feed_positive hT t hfeed,hv,?_,?_⟩
    · rw [tokenReserve_cons]
      exact tokenReserve_mono _ hres
    · simpa [List.append_assoc] using recovery_feed_path hT hfeed
        ((ts.map ExtendedToken.word).flatten++U)
  | dormant outer x fs bs =>
    by_cases ht : t=.first
    · subst t
      obtain ⟨v,us,k,hk,hv,hres,hpath⟩ :=
        dormant_first_progress outer fs x bs ts T U hT hvalid hfit
      exact ⟨v,us,k,hk,hv,hres,hpath⟩
    · obtain ⟨k,hfeed⟩ := dormant_nonfirst_step t outer fs x bs T hT ht
      let v := RecoveryShape.dormant (t.restoreFrame::outer) x fs bs
      refine ⟨v,ts,k,recovery_feed_positive hT t hfeed,hvalid,?_,?_⟩
      · rw [tokenReserve_cons]
        change tokenReserve ts (t.kind.reserve (x.outerBudget outer fs bs))≤
          tokenReserve ts (x.outerBudget (t.restoreFrame::outer) fs bs)
        simp [DormantSpec.outerBudget,List.map_cons,reserveCapacity,t.restore_kind]
      · simpa [v,List.append_assoc] using recovery_feed_path hT hfeed
          ((ts.map ExtendedToken.word).flatten++U)

#print axioms dormant_first_progress
#print axioms recovery_progress
end H013Separator
