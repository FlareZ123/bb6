import H013CreditStable

namespace H013Separator
open Mode

/-- An outer restoration transforms the shadow and actual latent ledgers
with the same pessimistic reserve map, while the local capacity takes
the exact phase-zero map. This retains both credit margins. -/
theorem dormant_restore_credit (t : ExtendedToken) (outer fs : List ExtendedFrame)
    (x : DormantSpec) (bs : List Bool) (c : Nat)
    (h : (RecoveryShape.dormant outer x fs bs).credit c)
    (hd : IsDyadic (extendedSize outer x.bits))
    (hf : 0<t.kind.reserve c) :
    (RecoveryShape.dormant (t.restoreFrame::outer) x fs bs).credit (t.kind.reserve c) := by
  obtain ⟨c0,he,hb,hm⟩ := h
  refine ⟨c0,?_,hb,?_⟩
  · simp [reserveCapacity,t.restore_kind,← he]
  · rw [extendedSize_cons_actual]
    simp only [DormantSpec.outerBudget,List.map_cons,reserveCapacity,t.restore_kind]
    change CreditMargin (t.kind.reserve (x.outerBudget outer fs bs)) (t.kind.reserve c)
      (t.restoreFrame.actual (extendedSize outer x.bits))
    cases t with
    | counter n =>
      simpa [ExtendedToken.kind,FrameKind.reserve,ExtendedToken.restoreFrame,ExtendedFrame.actual,bval_zeros]
        using hm.counter (p := 2^n) hf
    | sealed n =>
      simpa [ExtendedToken.kind,FrameKind.reserve,ExtendedToken.restoreFrame,ExtendedFrame.actual,bval_zeros]
        using hm.counter (p := 2^n) hf
    | first => exact hm.ceil_half hd
    | second => exact hm.ceil_half hd
    | pass => exact hm.pass hf

/-- First-child safe service halves both ledgers and the positive dyadic
local capacity. The outer frame kinds and the latent activation spec
are preserved except for the new doubler. -/
theorem dormant_safe_credit (outer fs gs : List ExtendedFrame)
    (x y : DormantSpec) (bs : List Bool) (c : Nat)
    (h : (RecoveryShape.dormant outer x fs bs).credit c)
    (hd : IsDyadic (extendedSize outer x.bits))
    (hq : 1<extendedSize outer x.bits)
    (hkind : gs.map ExtendedFrame.kind=outer.map ExtendedFrame.kind)
    (hb : y.budget fs bs=x.budget fs bs)
    (hcap : extendedSize (.double::gs) y.bits=extendedSize outer x.bits/2) :
    (RecoveryShape.dormant (.double::gs) y fs bs).credit (c/2) := by
  obtain ⟨c0,he,hinner,hm⟩ := h
  refine ⟨c0,?_,by omega,?_⟩
  · simp [reserveCapacity,ExtendedFrame.kind,FrameKind.reserve,hkind,← he]
  · rw [hcap]
    have hres : y.outerBudget (.double::gs) fs bs=x.outerBudget outer fs bs/2 := by
      simp [DormantSpec.outerBudget,reserveCapacity,ExtendedFrame.kind,FrameKind.reserve,hkind,hb]
    rw [hres]
    exact hm.floor_half hd hq

theorem dormant_first_progress_credit (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (ts : List ExtendedToken) (T U : List Nat) (hT : GoodWord T)
    (hvalid : (RecoveryShape.dormant outer x fs bs).valid)
    (hpower : (RecoveryShape.dormant outer x fs bs).powered)
    (c : Nat) (hc : (RecoveryShape.dormant outer x fs bs).credit c)
    (hfit : 0<tokenReserve (.first::ts) c) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (c' K : Nat), 0<K ∧
      v.valid ∧ v.powered ∧ v.credit c' ∧
      tokenReserve (.first::ts) c=tokenReserve us c' ∧
      Path K (offer ((RecoveryShape.dormant outer x fs bs).state T)
        (((.first::ts : List ExtendedToken).map ExtendedToken.word).flatten++U))
        (offer (v.state T) ((us.map ExtendedToken.word).flatten++U)) := by
  let W := extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T))))
  let V := (ts.map ExtendedToken.word).flatten++U
  have hg : GoodWord W := extended_good outer
    (x.word_good (extended_good fs (good_one (good_append (bits_good bs) hT))))
  have hcp : 0<c := by
    by_cases hn : 0<c
    · exact hn
    · have hz : c=0 := by omega
      rw [hz,tokenReserve_zero] at hfit
      omega
  by_cases hf : bval x.bits+2*extendedDemand outer 1<2^x.bits.length
  · obtain ⟨gs,ys,k,hl,hp,hkind,hbudget,hcap,hiter⟩ :=
      dormant_ordinary_capacity x outer fs bs T hT 1 hf
    let y : DormantSpec := ⟨x.d,ys⟩
    let M := extendedWord gs (y.word (extendedWord fs (1::(bitsL bs++T))))
    have hm : GoodWord M := hiter.good_end hg
    have hfeed : Feed (9+k+7) ⟨F,W,[]⟩ [1,2] ⟨F,1::0::M,[]⟩ :=
      (F12_pair_factor _ W _ (inv_D W hg)).2
        ⟨k,7,⟨F,M,[]⟩,rfl,hiter.one,F_token_second M hm⟩
    let v := RecoveryShape.dormant (.double::gs) y fs bs
    have hpath := recovery_feed_path (s := RecoveryShape.dormant outer x fs bs)
      (v := v) (T := T) hT hfeed V
    have hq : 1<extendedSize outer x.bits := by
      have h := (extendedSafeLimit_iff outer x.bits 1).1 hf
      unfold extendedSize
      omega
    have hsize : extendedSize (.double::gs) y.bits=extendedSize outer x.bits/2 := by
      rw [extendedSize_double]
      change (extendedSize gs ys+1)/2=_
      omega
    refine ⟨v,ts,c/2,9+k+7,by omega,?_,?_,?_,?_,?_⟩
    · exact ⟨hvalid.1,hvalid.2.1,by simpa [y,hl] using hvalid.2.2⟩
    · change IsDyadic (extendedSize (.double::gs) y.bits)
      rw [hsize]
      exact dyadic_floor_half hpower hq
    · exact dormant_safe_credit outer fs gs x y bs c hc hpower hq hkind hbudget hsize
    · rw [tokenReserve_cons]; rfl
    · simpa [V,ExtendedToken.word,List.append_assoc] using hpath
  · obtain ⟨c0,hcredit,hbase,hmargin⟩ := hc
    have h0 : 0<c0 := by
      by_cases hn : 0<c0
      · exact hn
      · have hz : c0=0 := by omega
        rw [hz,reserveCapacity_zero] at hcredit
        omega
    have hb : 0<x.budget fs bs := by omega
    obtain ⟨gs,cs,more,k,hl,hp,hkind,hs,hr,hk,hpath⟩ :=
      dormant_activate x outer fs bs T (1::1::0::V) hT hvalid.2.2 (by omega)
        (x.budget_demands fs bs hb)
    let v := RecoveryShape.stable x.frontier gs cs
    have hstart := F12_enter W V
    have hpath' : Path k ⟨D,W,1::1::0::V⟩
        (offer (v.state T) ((more.map ExtendedToken.word).flatten++1::1::0::V)) := hpath
    have hlen := hvalid.1
    have heven := hvalid.2.1
    refine ⟨v,more++(.second::ts),c0,9+k,by omega,⟨by omega,by omega⟩,trivial,?_,?_,?_⟩
    · change c0≤min (extendedSize gs cs) (freshReserve gs cs) ∧
        ((x.frontier=.e ∨ x.frontier=.f2) → 2*c0≤min (extendedSize gs cs) (freshReserve gs cs)+1)
      rw [hs,hr]
      change c0≤x.budget fs bs ∧ (_ → 2*c0≤x.budget fs bs+1)
      exact ⟨by omega,fun _ => hbase⟩
    · rw [tokenReserve_cons,tokenReserve_append,tokenReserve_cons]
      change tokenReserve ts (c/2)=tokenReserve ts (tokenReserve more c0/2)
      unfold tokenReserve
      rw [hkind,← hcredit]
    · simpa [V,W,v,RecoveryShape.state,ExtendedToken.word,List.map_append,List.flatten_append,List.append_assoc]
        using path_append hstart hpath'

/-- The shadow ledger is exactly conserved, even when nested activation
releases more tokens. This is stronger than a lower bound on the final
actual budget: the terminal local-size margin is also preserved. -/
theorem recovery_progress_credit (s : RecoveryShape) (t : ExtendedToken) (ts : List ExtendedToken)
    (T U : List Nat) (hT : GoodWord T) (hvalid : s.valid) (hpower : s.powered)
    (c : Nat) (hc : s.credit c) (hfit : 0<tokenReserve (t::ts) c) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (c' K : Nat), 0<K ∧
      v.valid ∧ v.powered ∧ v.credit c' ∧
      tokenReserve (t::ts) c=tokenReserve us c' ∧
      Path K (offer (s.state T) (((t::ts).map ExtendedToken.word).flatten++U))
        (offer (v.state T) ((us.map ExtendedToken.word).flatten++U)) := by
  have hp : 0<t.kind.reserve c := by
    by_cases hn : 0<t.kind.reserve c
    · exact hn
    · have hz : t.kind.reserve c=0 := by omega
      rw [tokenReserve_cons,hz,tokenReserve_zero] at hfit
      omega
  cases s with
  | stable q fs bs =>
    obtain ⟨v,k,hv,hvp,hcr,hfeed⟩ := stable_recovery_step_credit q fs bs t T hT hvalid.1 hvalid.2 c hc hp
    refine ⟨v,ts,t.kind.reserve c,k,recovery_feed_positive hT t hfeed,hv,hvp,hcr,tokenReserve_cons ..,?_⟩
    simpa [List.append_assoc] using recovery_feed_path hT hfeed ((ts.map ExtendedToken.word).flatten++U)
  | dormant outer x fs bs =>
    by_cases ht : t=.first
    · subst t
      exact dormant_first_progress_credit outer fs x bs ts T U hT hvalid hpower c hc hfit
    · obtain ⟨k,hfeed⟩ := dormant_nonfirst_step t outer fs x bs T hT ht
      let v := RecoveryShape.dormant (t.restoreFrame::outer) x fs bs
      refine ⟨v,ts,t.kind.reserve c,k,recovery_feed_positive hT t hfeed,hvalid,
        restore_dyadic t outer x.bits hpower,dormant_restore_credit t outer fs x bs c hc hpower hp,
        tokenReserve_cons ..,?_⟩
      simpa [v,List.append_assoc] using recovery_feed_path hT hfeed ((ts.map ExtendedToken.word).flatten++U)

#print axioms dormant_restore_credit
#print axioms dormant_safe_credit
#print axioms dormant_first_progress_credit
#print axioms recovery_progress_credit
end H013Separator
