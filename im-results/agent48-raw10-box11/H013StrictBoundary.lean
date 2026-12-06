import H013InnerMargin

namespace H013Separator
open Mode

/-- At an even dormant register the actual reserve contains two copies
of the conserved credit, not two copies minus one. The stable modes
retain their original credit predicate. -/
def RecoveryShape.evenMargin (s : RecoveryShape) (c : Nat) : Prop :=
  match s with
  | .stable _ _ _ => True
  | .dormant outer x fs bs => bval x.bits%2=0 → 2*c≤x.outerBudget outer fs bs

def RecoveryShape.strictCredit (s : RecoveryShape) (c : Nat) : Prop :=
  s.credit c ∧ s.evenMargin c

private theorem strict_F2_bridge (b : F2Bridge) (fs : List ExtendedFrame) (bs : List Bool)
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

theorem stable_recovery_step_strict (q : RecoveryMode) (fs : List ExtendedFrame) (bs : List Bool)
    (t : ExtendedToken) (T : List Nat) (hT : GoodWord T)
    (hw : 0<bs.length) (hb : bval bs%2=0)
    (c : Nat) (hc : (RecoveryShape.stable q fs bs).credit c)
    (hfit : 0<t.kind.reserve c) :
    ∃ (s : RecoveryShape) (K : Nat), s.valid ∧ s.powered ∧
      s.strictCredit (t.kind.reserve c) ∧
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
    refine ⟨⟨Nat.le_min.mpr ⟨Nat.le_trans h1 hs,Nat.le_trans h2 hr⟩,?_⟩,?_⟩
    · intro ht
      have H : t=.first ∨ t=.pass := by
        cases t <;> simp [ExtendedToken.c0Mode] at ht ⊢
      obtain ⟨H1,H2⟩ := hstrong H
      change 2*t.kind.reserve c≤min (extendedSize gs cs) (freshReserve gs cs)+1
      omega
    · trivial
  | e =>
    obtain ⟨k,hk,hx,hfeed⟩ := E_dormant_create t L hg
    have hc2 : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs) := by
      have H := hc.2 (Or.inl rfl)
      omega
    have hcpos := frame_reserve_pos_ge_two t.kind hfit
    refine ⟨.dormant [] t.eDormant fs bs,k,⟨hw,hb,hx⟩,eDormant_dyadic t,
      ⟨E_dormant_credit t fs bs c hcpos hc2,?_⟩,hfeed⟩
    intro he
    simpa [DormantSpec.outerBudget,reserveCapacity] using E_even_margin t fs bs c hcpos hc2 he
  | f2 =>
    have hc2 : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs) := by
      have H := hc.2 (Or.inr rfl)
      omega
    have hcr := t.kind.reserve_mono hc.1
    cases t with
    | counter n =>
      obtain ⟨gs,k,hs,hfeed⟩ := strict_F2_bridge (.counter n) fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,⟨⟨Nat.le_trans hcr hs,by simp⟩,trivial⟩,hfeed⟩
    | second =>
      obtain ⟨gs,k,hs,hfeed⟩ := strict_F2_bridge .second fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,⟨⟨Nat.le_trans hcr hs,by simp⟩,trivial⟩,hfeed⟩
    | first =>
      obtain ⟨gs,k,hs,hfeed⟩ := strict_F2_bridge .first fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,⟨⟨Nat.le_trans hcr hs,by simp⟩,trivial⟩,hfeed⟩
    | sealed n =>
      refine ⟨.dormant [] (f2SealDormant n) fs bs,13+6*n,⟨hw,hb,by simp [f2SealDormant]⟩,f2Seal_dyadic n,
        ⟨F2_seal_credit n fs bs c (frame_reserve_pos_ge_two _ hfit) hc2,?_⟩,F2_seal_dormant n L hg⟩
      intro _
      simpa [DormantSpec.outerBudget,reserveCapacity,ExtendedToken.kind] using
        F2_seal_even_margin n fs bs c (frame_reserve_pos_ge_two _ hfit) hc2
    | pass =>
      refine ⟨.dormant [] f2PassDormant fs bs,23,⟨hw,hb,by decide⟩,f2Pass_dyadic,
        ⟨F2_pass_credit fs bs c (frame_reserve_pos_ge_two _ hfit) hc2,?_⟩,F2_pass_dormant L hg⟩
      intro he
      simp [f2PassDormant,bval] at he
  | f =>
    have hcr := t.kind.reserve_mono hc.1
    obtain ⟨gs,cs,k,hl,hp,hs,hfeed⟩ := stable_F_token t fs bs T hT (by omega)
    exact ⟨.stable .f gs cs,k,⟨by omega,by omega⟩,trivial,⟨⟨Nat.le_trans hcr hs,by simp⟩,trivial⟩,hfeed⟩

theorem dormant_first_progress_strict (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (ts : List ExtendedToken) (T U : List Nat) (hT : GoodWord T)
    (hvalid : (RecoveryShape.dormant outer x fs bs).valid)
    (hpower : (RecoveryShape.dormant outer x fs bs).powered)
    (c : Nat) (hc : (RecoveryShape.dormant outer x fs bs).strictCredit c)
    (hfit : 0<tokenReserve (.first::ts) c) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (c' K : Nat), 0<K ∧
      v.valid ∧ v.powered ∧ v.strictCredit c' ∧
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
    · refine ⟨dormant_safe_credit outer fs gs x y bs c hc.1 hpower hq hkind hbudget hsize,?_⟩
      intro he
      have he0 : bval x.bits%2=0 := by simpa [y,hp] using he
      exact even_margin_safe outer fs gs x y bs c hkind hbudget (hc.2 he0)
    · rw [tokenReserve_cons]; rfl
    · simpa [V,ExtendedToken.word,List.append_assoc] using hpath
  · obtain ⟨c0,hcredit,hbase,hmargin⟩ := hc.1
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
    · refine ⟨?_,trivial⟩
      change c0≤min (extendedSize gs cs) (freshReserve gs cs) ∧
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
theorem recovery_progress_strict (s : RecoveryShape) (t : ExtendedToken) (ts : List ExtendedToken)
    (T U : List Nat) (hT : GoodWord T) (hvalid : s.valid) (hpower : s.powered)
    (c : Nat) (hc : s.strictCredit c) (hfit : 0<tokenReserve (t::ts) c) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (c' K : Nat), 0<K ∧
      v.valid ∧ v.powered ∧ v.strictCredit c' ∧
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
    obtain ⟨v,k,hv,hvp,hcr,hfeed⟩ := stable_recovery_step_strict q fs bs t T hT hvalid.1 hvalid.2 c hc.1 hp
    refine ⟨v,ts,t.kind.reserve c,k,recovery_feed_positive hT t hfeed,hv,hvp,hcr,tokenReserve_cons ..,?_⟩
    simpa [List.append_assoc] using recovery_feed_path hT hfeed ((ts.map ExtendedToken.word).flatten++U)
  | dormant outer x fs bs =>
    by_cases ht : t=.first
    · subst t
      exact dormant_first_progress_strict outer fs x bs ts T U hT hvalid hpower c hc hfit
    · obtain ⟨k,hfeed⟩ := dormant_nonfirst_step t outer fs x bs T hT ht
      let v := RecoveryShape.dormant (t.restoreFrame::outer) x fs bs
      refine ⟨v,ts,t.kind.reserve c,k,recovery_feed_positive hT t hfeed,hvalid,
        restore_dyadic t outer x.bits hpower,⟨dormant_restore_credit t outer fs x bs c hc.1 hpower hp,
          fun he => even_margin_restore t outer fs x bs c (hc.2 he)⟩,
        tokenReserve_cons ..,?_⟩
      simpa [v,List.append_assoc] using recovery_feed_path hT hfeed ((ts.map ExtendedToken.word).flatten++U)

theorem shadow_A_activate_strict (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (h : ShadowRootInvariant outer fs x bs)
    (hf : extendedSize outer x.bits=1) :
    ∃ (s : RecoveryShape) (ts : List ExtendedToken) (c K : Nat), 0<K ∧ s.valid ∧ s.powered ∧
      s.strictCredit c ∧ 0<tokenReserve ts c ∧
      Path K ⟨A,4::dormantRootWord outer fs x bs,[]⟩
        (offer (s.state []) ((ts.map ExtendedToken.word).flatten++[1,1,2,1])) := by
  obtain ⟨hw,he,hx,hd,hr⟩ := h
  have hb : 0<x.budget fs bs := by
    have H := x.rootShadow_le outer fs bs
    have H0 : 0<x.outerBudget outer fs bs := by omega
    by_cases hz : x.budget fs bs=0
    · simp [DormantSpec.outerBudget,hz,reserveCapacity_zero] at H0
    · omega
  have hbad : 2^x.bits.length≤bval x.bits+2*extendedDemand outer 1 := by
    by_cases hsafe : bval x.bits+2*extendedDemand outer 1<2^x.bits.length
    · have H := (extendedSafeLimit_iff outer x.bits 1).1 hsafe
      unfold extendedSize at hf
      omega
    · omega
  obtain ⟨gs,cs,ts,k,hl,hp,hkind,hs,hfr,hpos,hpath⟩ :=
    dormant_activate x outer fs bs [] [1,1,2,1] (by simp [GoodWord]) hx hbad
      (x.budget_demands fs bs hb)
  let W := dormantRootWord outer fs x bs
  have hstart := path_append (A4_return W) (A100_sweep 0 W)
  let s := RecoveryShape.stable x.frontier gs cs
  let c := x.rootCredit fs bs
  refine ⟨s,ts,c,23+k,by omega,⟨by omega,by omega⟩,trivial,?_,?_,?_⟩
  · refine ⟨?_,trivial⟩
    change c≤min (extendedSize gs cs) (freshReserve gs cs) ∧
      ((x.frontier=.e ∨ x.frontier=.f2) → 2*c≤min (extendedSize gs cs) (freshReserve gs cs)+1)
    rw [hs,hfr]
    change c≤x.budget fs bs ∧ (_ → 2*c≤x.budget fs bs+1)
    refine ⟨x.rootCredit_le fs bs,?_⟩
    intro ht
    have hne : x.frontier≠.c0 := by rcases ht with h | h <;> simp [h]
    simp [c,DormantSpec.rootCredit,hne]
    omega
  · unfold tokenReserve
    rw [hkind]
    change 0<x.rootShadow outer fs bs
    omega
  · have H : Path k ⟨D,W,[1,1,2,1]⟩
        (offer (recoveryState x.frontier (extendedWord gs (1::bitsL cs)))
          ((ts.map ExtendedToken.word).flatten++[1,1,2,1])) := by
      simpa [W,dormantRootWord] using hpath
    simpa [s,RecoveryShape.state] using path_append hstart H

inductive StrictRegion : State → Prop where
  | stable (fs : List ExtendedFrame) (bs : List Bool) :
      ReserveInvariant fs bs →
      StrictRegion ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
  | dormant (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) :
      ShadowRootInvariant outer fs x bs →
      StrictRegion ⟨A,4::dormantRootWord outer fs x bs,[]⟩
  | recover (s : RecoveryShape) (ts : List ExtendedToken) (c : Nat) :
      s.valid → s.powered → s.strictCredit c → 0<tokenReserve ts c →
      StrictRegion (offer (s.state []) ((ts.map ExtendedToken.word).flatten++closeWord))

/-- The remaining obstruction types are terminal, not arbitrary
intermediate control states. They are necessary boundaries of this
particular invariant, not asserted halting configurations. -/
inductive StrictBoundary : State → Prop where
  | c0 (fs : List ExtendedFrame) (bs : List Bool) :
      (RecoveryShape.stable .c0 fs bs).valid →
      0<(RecoveryShape.stable .c0 fs bs).budget →
      StrictBoundary (offer ((RecoveryShape.stable .c0 fs bs).state []) closeWord)
  | eUnit (fs : List ExtendedFrame) (bs : List Bool) :
      (RecoveryShape.stable .e fs bs).valid →
      (RecoveryShape.stable .e fs bs).budget=1 →
      StrictBoundary (offer ((RecoveryShape.stable .e fs bs).state []) closeWord)
  | dormantUnit (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) :
      (RecoveryShape.dormant outer x fs bs).valid →
      extendedSize outer x.bits=1 → x.rootShadow outer fs bs=1 → x.frontier=.e →
      StrictBoundary (offer ((RecoveryShape.dormant outer x fs bs).state []) closeWord)
  | oddDormant (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) :
      (RecoveryShape.dormant outer x fs bs).valid →
      IsDyadic (extendedSize outer x.bits) →
      x.frontier=.e → 1<extendedSize outer x.bits →
      x.rootShadow outer fs bs<extendedSize outer x.bits →
      StrictBoundary (offer ((RecoveryShape.dormant outer x fs bs).state []) closeWord)


theorem strict_region_step {s : State} (h : StrictRegion s) :
    StrictBoundary s ∨ ∃ t K, 0<K ∧ Path K s t ∧ StrictRegion t := by
  cases h with
  | stable fs bs hi =>
    by_cases hf : 1<extendedSize fs bs
    · obtain ⟨gs,cs,k,hk,hv,hs,hpath⟩ := reserve_A_ordinary_positive fs bs hi hf
      exact Or.inr ⟨_,k,hk,hpath,.stable gs cs hv⟩
    · have hq : extendedSize fs bs=1 := by unfold extendedSize at *; omega
      obtain ⟨cs,ts,k,hzero,hw,he,hfit,hpos,hpath⟩ := stable_A_enter_recovery fs bs hi hq
      let v := RecoveryShape.stable .c0 [] cs
      let c := min (extendedSize [] cs) (freshReserve [] cs)
      have hv : v.valid := ⟨hw,he⟩
      have hc : v.strictCredit c := ⟨⟨Nat.le_refl _,by simp⟩,trivial⟩
      refine Or.inr ⟨_,k,hpos,?_,.recover v ts c hv trivial hc hfit⟩
      simpa [v,RecoveryShape.state,closeWord] using hpath
  | dormant outer fs x bs hi =>
    by_cases hf : 1<extendedSize outer x.bits
    · obtain ⟨gs,y,k,hk,hv,hpath⟩ := shadow_A_ordinary outer fs x bs hi hf
      exact Or.inr ⟨_,k,hk,hpath,.dormant gs fs y bs hv⟩
    · have hq : extendedSize outer x.bits=1 := by unfold extendedSize at *; omega
      obtain ⟨v,ts,c,k,hk,hv,hd,hc,hfit,hpath⟩ := shadow_A_activate_strict outer fs x bs hi hq
      exact Or.inr ⟨_,k,hk,by simpa [closeWord] using hpath,.recover v ts c hv hd hc hfit⟩
  | recover v ts c hv hd hc hfit =>
    cases ts with
    | cons t ts =>
      obtain ⟨w,us,c',k,hk,hw,hpow,hcr,heq,hpath⟩ :=
        recovery_progress_strict v t ts [] closeWord (by simp [GoodWord]) hv hd c hc hfit
      exact Or.inr ⟨_,k,hk,hpath,.recover w us c' hw hpow hcr (heq ▸ hfit)⟩
    | nil =>
      have hp : 0<c := by simpa [tokenReserve,reserveCapacity] using hfit
      have hb := RecoveryShape.credit_le hc.1 hp
      cases v with
      | stable q fs bs =>
        cases q with
        | c0 =>
          exact Or.inl (by simpa using StrictBoundary.c0 fs bs hv (by omega))
        | e =>
          by_cases hB : 2≤(RecoveryShape.stable .e fs bs).budget
          · obtain ⟨hroot,hpath⟩ := shadow_E_close fs bs hv hB
            exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.dormant [] fs eCloseDormant bs hroot⟩
          · exact Or.inl (by simpa using StrictBoundary.eUnit fs bs hv (by omega))
        | f2 =>
          obtain ⟨hroot,hpath⟩ := stable_F2_close_invariant fs bs hv (by omega)
          exact Or.inr ⟨_,16,by decide,by simpa [closeWord] using hpath,.stable (.sealed []::fs) bs hroot⟩
        | f =>
          obtain ⟨hroot,hpath⟩ := stable_F_close_invariant fs bs hv (by omega)
          exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.stable (.double::fs) bs hroot⟩
      | dormant outer x fs bs =>
        by_cases hm : 2*((extendedSize outer x.bits+1)/2)≤x.rootShadow outer fs bs
        · obtain ⟨hroot,hpath⟩ := shadow_F_close outer fs x bs hv.1 hv.2.1 hv.2.2 hd hm
          exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.dormant (.double::outer) fs x bs hroot⟩
        · by_cases he : bval x.bits%2=0
          · obtain ⟨hroot,hpath⟩ := even_margin_close outer fs x bs c hv hd hc.1 hp he (hc.2 he)
            exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.dormant (.double::outer) fs x bs hroot⟩
          · have hodd : x.frontier=.e := by simp [DormantSpec.frontier,he]
            have H := RecoveryShape.credit_shadow outer fs x bs c hc.1
            by_cases hq : extendedSize outer x.bits=1
            · have hsh : x.rootShadow outer fs bs=1 := by rw [hq] at hm; omega
              exact Or.inl (.dormantUnit outer fs x bs hv hq hsh hodd)
            · have hpos : 0<extendedSize outer x.bits := by unfold extendedSize; omega
              have hq' : 1<extendedSize outer x.bits := by omega
              have hround : 2*((extendedSize outer x.bits+1)/2)=extendedSize outer x.bits := by
                obtain ⟨k,hk⟩ := hd
                cases k with
                | zero => simp at hk; contradiction
                | succ k => rw [hk,Nat.pow_succ]; omega
              rw [hround] at hm
              exact Or.inl (.oddDormant outer fs x bs hv hd hodd hq' (by omega))

/-- Induction on the *primitive* halt clock does not need a bound on
the recovery stack or on the number of nested activations. -/
theorem strict_halt_boundary (n : Nat) (s : State) (hi : Inv s) (hreg : StrictRegion s)
    (hh : RawHalt n (decode s)) :
    ∃ k t, k≤n ∧ Path k s t ∧ StrictBoundary t := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases strict_region_step hreg with hbad | ⟨t,K,hK,hpath,ht⟩
    · exact ⟨0,s,by omega,.nil _,hbad⟩
    · obtain ⟨hi',hrun⟩ := path_sound hi hpath
      obtain ⟨hKn,hhalt⟩ := rawHalt_after hh hrun
      obtain ⟨k,v,hk,hp,hb⟩ := ih (n-K) (by omega) t hi' ht hhalt
      exact ⟨K+k,v,by omega,path_append hpath hp,hb⟩

theorem firstCreditRoot_strict_region : StrictRegion firstCreditRoot :=
  .stable [.double] [false,true,false,false] (by
    refine ⟨by decide,by decide,?_⟩
    decide)

theorem blank_halt_strict_boundary (n : Nat) (hh : RawHalt n (decode start)) :
    ∃ k t, k≤n ∧ run k (decode start)=some (decode t) ∧ StrictBoundary t := by
  obtain ⟨hkn,hhalt⟩ := rawHalt_after hh firstCreditRoot_run
  obtain ⟨k,t,hk,hpath,hbad⟩ := strict_halt_boundary (n-432) firstCreditRoot
    firstCreditRoot_inv firstCreditRoot_strict_region hhalt
  have hrun := (path_sound firstCreditRoot_inv hpath).2
  refine ⟨432+k,t,by omega,?_,hbad⟩
  rw [run_add,firstCreditRoot_run]
  exact hrun


#print axioms stable_recovery_step_strict
#print axioms recovery_progress_strict
#print axioms shadow_A_activate_strict
#print axioms strict_region_step
#print axioms blank_halt_strict_boundary
end H013Separator
