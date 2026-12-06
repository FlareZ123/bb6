import H013RecoveryProgress
import H013DyadicBudget

namespace H013Separator
open Mode

/-- Only powers of two occur as the local service capacity of a
dormant register created by E/F2 and manipulated by recovery tokens. -/
def IsDyadic (s : Nat) : Prop := ∃ k : Nat, s=2^k

theorem dyadic_pow_floor (k : Nat) : dyadicFloor (2^k)=2^k := by
  unfold dyadicFloor
  have H := Nat.two_pow_pos k
  have h : (2^k).log2=k := (Nat.log2_eq_iff (by omega)).2
    ⟨Nat.le_refl _,by rw [Nat.pow_succ]; omega⟩
  rw [h]

theorem dyadic_ceil_half {s : Nat} (h : IsDyadic s) : IsDyadic ((s+1)/2) := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => exact ⟨0,by decide⟩
  | succ k => exact ⟨k,by rw [Nat.pow_succ]; omega⟩

theorem dyadic_floor_half {s : Nat} (h : IsDyadic s) (hs : 1<s) :
    IsDyadic (s/2) := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => simp at hs
  | succ k => exact ⟨k,by rw [Nat.pow_succ]; omega⟩

theorem dyadic_scaled {s : Nat} (n : Nat) (h : IsDyadic s) : IsDyadic (2^n*s) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨n+k,(Nat.pow_add ..).symm⟩

theorem dyadic_close_threshold {s : Nat} (h : IsDyadic s) :
    closeThreshold s=if s=1 then 2 else s := by
  obtain ⟨k,rfl⟩ := h
  rw [close_threshold_exact _ (Nat.two_pow_pos _),dyadic_pow_floor]
  cases k with
  | zero => decide
  | succ k =>
    have H := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    have h1 : 2^k*2+1≠2*(2^k*2) := by omega
    have h2 : 2^k*2≠1 := by omega
    simp [h1,h2]

theorem extendedSize_nil_low (bs : List Bool) (hw : 0<bs.length)
    (hb : bval bs≤1) : extendedSize [] bs=2^(bs.length-1) := by
  let z := extendedSafeLimit [] bs
  have h1 := (extendedSafeLimit_iff [] bs z).2 (Nat.le_refl _)
  have h2 : ¬ bval bs+2*extendedDemand [] (z+1)<2^bs.length := by
    intro h
    have H := (extendedSafeLimit_iff [] bs (z+1)).1 h
    omega
  change bval bs+2*z<2^bs.length at h1
  change ¬ bval bs+2*(z+1)<2^bs.length at h2
  have he : 2^bs.length=2^(bs.length-1)*2 := by
    exact (congrArg (fun x : Nat => 2^x) (show bs.length=bs.length-1+1 by omega)).trans (Nat.pow_succ 2 (bs.length-1))
  change z+1=2^(bs.length-1)
  omega

theorem eDormant_dyadic (t : ExtendedToken) : IsDyadic (extendedSize [] t.eDormant.bits) := by
  refine ⟨t.eDormant.bits.length-1,extendedSize_nil_low _ ?_ ?_⟩
  · cases t <;> simp [ExtendedToken.eDormant]
  · cases t <;> simp [ExtendedToken.eDormant,bval_zeros,bval]

theorem f2Seal_dyadic (n : Nat) : IsDyadic (extendedSize [] (f2SealDormant n).bits) := by
  refine ⟨n,?_⟩
  rw [extendedSize_nil_low _ (by simp [f2SealDormant]) (by simp [f2SealDormant,bval_zeros])]
  simp [f2SealDormant]

theorem f2Pass_dyadic : IsDyadic (extendedSize [] f2PassDormant.bits) := by
  refine ⟨0,?_⟩
  rw [extendedSize_nil_low _ (by decide) (by decide)]
  rfl

theorem restore_dyadic (t : ExtendedToken) (outer : List ExtendedFrame) (bs : List Bool)
    (h : IsDyadic (extendedSize outer bs)) : IsDyadic (extendedSize (t.restoreFrame::outer) bs) := by
  rw [extendedSize_cons_actual]
  cases t with
  | counter n =>
    simpa [ExtendedToken.restoreFrame,ExtendedFrame.actual,bval_zeros] using dyadic_scaled n h
  | sealed n =>
    simpa [ExtendedToken.restoreFrame,ExtendedFrame.actual,bval_zeros] using dyadic_scaled n h
  | first => exact dyadic_ceil_half h
  | second => exact dyadic_ceil_half h
  | pass => exact h

def RecoveryShape.powered : RecoveryShape → Prop
  | .stable _ _ _ => True
  | .dormant outer x _ _ => IsDyadic (extendedSize outer x.bits)

#print axioms dyadic_close_threshold
#print axioms extendedSize_nil_low
#print axioms eDormant_dyadic
#print axioms restore_dyadic
private theorem power_F2_bridge (b : F2Bridge) (fs : List ExtendedFrame) (bs : List Bool)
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

theorem stable_recovery_step_powered (q : RecoveryMode) (fs : List ExtendedFrame) (bs : List Bool)
    (t : ExtendedToken) (T : List Nat) (hT : GoodWord T)
    (hw : 0<bs.length) (hb : bval bs%2=0)
    (hfit : 0<t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))) :
    ∃ (s : RecoveryShape) (K : Nat), s.valid ∧ s.powered ∧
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
    exact ⟨.stable t.c0Mode gs cs,k,⟨by omega,hp⟩,trivial,
      Nat.le_min.mpr ⟨Nat.le_trans h1 hs,Nat.le_trans h2 hr⟩,hfeed⟩
  | e =>
    obtain ⟨k,hk,hx,hfeed⟩ := E_dormant_create t L hg
    exact ⟨.dormant [] t.eDormant fs bs,k,⟨hw,hb,hx⟩,eDormant_dyadic t,E_dormant_budget t fs bs hfit,hfeed⟩
  | f2 =>
    cases t with
    | counter n =>
      obtain ⟨gs,k,hs,hfeed⟩ := power_F2_bridge (.counter n) fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,hs,hfeed⟩
    | second =>
      obtain ⟨gs,k,hs,hfeed⟩ := power_F2_bridge .second fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,hs,hfeed⟩
    | first =>
      obtain ⟨gs,k,hs,hfeed⟩ := power_F2_bridge .first fs bs T hT
      exact ⟨.stable .f gs bs,k,⟨hw,hb⟩,trivial,hs,hfeed⟩
    | sealed n =>
      exact ⟨.dormant [] (f2SealDormant n) fs bs,13+6*n,⟨hw,hb,by simp [f2SealDormant]⟩,f2Seal_dyadic n,
        F2_seal_budget n fs bs,F2_seal_dormant n L hg⟩
    | pass =>
      exact ⟨.dormant [] f2PassDormant fs bs,23,⟨hw,hb,by decide⟩,f2Pass_dyadic,
        F2_pass_budget fs bs,F2_pass_dormant L hg⟩
  | f =>
    obtain ⟨gs,cs,k,hl,hp,hs,hfeed⟩ := stable_F_token t fs bs T hT hfit
    exact ⟨.stable .f gs cs,k,⟨by omega,by omega⟩,trivial,hs,hfeed⟩

theorem dormant_ordinary_capacity (x : DormantSpec) (outer fs : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) (r : Nat)
    (hf : bval x.bits+2*extendedDemand outer r<2^x.bits.length) :
    ∃ (gs : List ExtendedFrame) (ys : List Bool) (K : Nat),
      ys.length=x.bits.length ∧ bval ys%2=bval x.bits%2 ∧
      gs.map ExtendedFrame.kind=outer.map ExtendedFrame.kind ∧
      ({d:=x.d,bits:=ys} : DormantSpec).budget fs bs=x.budget fs bs ∧
      extendedSize gs ys+r=extendedSize outer x.bits ∧
      FIter r K
        (extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T)))))
        (extendedWord gs (({d:=x.d,bits:=ys} : DormantSpec).word
          (extendedWord fs (1::(bitsL bs++T))))) := by
  let W := extendedWord fs (1::(bitsL bs++T))
  have hg : GoodWord W := extended_good fs (good_one (good_append (bits_good bs) hT))
  obtain ⟨gs,ys,k,hu,hl,hv,hk,ht⟩ :=
    extended_binary_range outer r x.bits (x.d.delimiter++W) (x.d.good hg) hf
  have he : bval ys%2=bval x.bits%2 := by omega
  refine ⟨gs,ys,k,hl,he,hu.same_kind,?_,?_,?_⟩
  · simp [DormantSpec.budget,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,hl,he]
  · have hc := hu.capacity_sub hl hv
    unfold extendedSize
    omega
  · simpa [DormantSpec.word,W,List.append_assoc] using ht

theorem dormant_first_progress_powered (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (ts : List ExtendedToken) (T U : List Nat) (hT : GoodWord T)
    (hvalid : (RecoveryShape.dormant outer x fs bs).valid)
    (hpower : (RecoveryShape.dormant outer x fs bs).powered)
    (hfit : 0<tokenReserve (.first::ts) (x.outerBudget outer fs bs)) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (K : Nat), 0<K ∧ v.valid ∧ v.powered ∧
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
    refine ⟨v,ts,9+k+7,by omega,?_,?_,?_,?_⟩
    · exact ⟨hvalid.1,hvalid.2.1,by simpa [y,hl] using hvalid.2.2⟩
    · change IsDyadic (extendedSize (.double::gs) ys)
      have hq : 1<extendedSize outer x.bits := by
        have h := (extendedSafeLimit_iff outer x.bits 1).1 hf
        unfold extendedSize
        omega
      rw [extendedSize_double]
      have he : (extendedSize gs ys+1)/2=extendedSize outer x.bits/2 := by omega
      rw [he]
      exact dyadic_floor_half hpower hq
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
    refine ⟨v,more++(.second::ts),9+k,by omega,⟨by omega,by omega⟩,trivial,?_,?_⟩
    · rw [tokenReserve_cons,tokenReserve_append,tokenReserve_cons]
      change tokenReserve ts (x.outerBudget outer fs bs/2)≤
        tokenReserve ts (tokenReserve more (min (extendedSize gs cs) (freshReserve gs cs))/2)
      rw [hbudget]
      exact Nat.le_refl _
    · simpa [V,W,v,RecoveryShape.state,ExtendedToken.word,List.map_append,List.flatten_append,List.append_assoc]
        using path_append hstart hpath'

theorem recovery_progress_powered (s : RecoveryShape) (t : ExtendedToken) (ts : List ExtendedToken)
    (T U : List Nat) (hT : GoodWord T) (hvalid : s.valid)
    (hpower : s.powered)
    (hfit : 0<tokenReserve (t::ts) s.budget) :
    ∃ (v : RecoveryShape) (us : List ExtendedToken) (K : Nat), 0<K ∧ v.valid ∧ v.powered ∧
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
    obtain ⟨v,k,hv,hvp,hres,hfeed⟩ := stable_recovery_step_powered q fs bs t T hT hvalid.1 hvalid.2 hp
    refine ⟨v,ts,k,recovery_feed_positive hT t hfeed,hv,hvp,?_,?_⟩
    · rw [tokenReserve_cons]
      exact tokenReserve_mono _ hres
    · simpa [List.append_assoc] using recovery_feed_path hT hfeed
        ((ts.map ExtendedToken.word).flatten++U)
  | dormant outer x fs bs =>
    by_cases ht : t=.first
    · subst t
      obtain ⟨v,us,k,hk,hv,hvp,hres,hpath⟩ :=
        dormant_first_progress_powered outer fs x bs ts T U hT hvalid hpower hfit
      exact ⟨v,us,k,hk,hv,hvp,hres,hpath⟩
    · obtain ⟨k,hfeed⟩ := dormant_nonfirst_step t outer fs x bs T hT ht
      let v := RecoveryShape.dormant (t.restoreFrame::outer) x fs bs
      refine ⟨v,ts,k,recovery_feed_positive hT t hfeed,hvalid,restore_dyadic t outer x.bits hpower,?_,?_⟩
      · rw [tokenReserve_cons]
        change tokenReserve ts (t.kind.reserve (x.outerBudget outer fs bs))≤
          tokenReserve ts (x.outerBudget (t.restoreFrame::outer) fs bs)
        simp [DormantSpec.outerBudget,List.map_cons,reserveCapacity,t.restore_kind]
      · simpa [v,List.append_assoc] using recovery_feed_path hT hfeed
          ((ts.map ExtendedToken.word).flatten++U)


#print axioms stable_recovery_step_powered
#print axioms dormant_first_progress_powered
#print axioms recovery_progress_powered
end H013Separator
