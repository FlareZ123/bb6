import H013CreditProgress

namespace H013Separator
open Mode

/-- Credit at activation must pay for a second live margin when the
reset frontier is E. At an even (C0) reset the entire budget is available. -/
def DormantSpec.rootCredit (x : DormantSpec) (fs : List ExtendedFrame) (bs : List Bool) : Nat :=
  if x.frontier=.c0 then x.budget fs bs else (x.budget fs bs+1)/2

def DormantSpec.rootShadow (x : DormantSpec) (outer fs : List ExtendedFrame) (bs : List Bool) : Nat :=
  reserveCapacity (outer.map ExtendedFrame.kind) (x.rootCredit fs bs)

theorem DormantSpec.rootCredit_le (x : DormantSpec) (fs : List ExtendedFrame) (bs : List Bool) :
    x.rootCredit fs bs≤x.budget fs bs := by
  unfold DormantSpec.rootCredit
  split <;> omega

theorem DormantSpec.rootShadow_le (x : DormantSpec) (outer fs : List ExtendedFrame) (bs : List Bool) :
    x.rootShadow outer fs bs≤x.outerBudget outer fs bs :=
  reserveCapacity_mono _ (x.rootCredit_le fs bs)

theorem RecoveryShape.credit_shadow (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (c : Nat) (hc : (RecoveryShape.dormant outer x fs bs).credit c) :
    c≤x.rootShadow outer fs bs := by
  obtain ⟨c0,he,hb,hm⟩ := hc
  rw [he]
  apply reserveCapacity_mono
  unfold DormantSpec.rootCredit
  split <;> omega

def ShadowRootInvariant (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) : Prop :=
  0<bs.length ∧ bval bs%2=0 ∧ 0<x.bits.length ∧
  IsDyadic (extendedSize outer x.bits) ∧ extendedSize outer x.bits≤x.rootShadow outer fs bs

theorem ShadowRootInvariant.weak {outer fs x bs} (h : ShadowRootInvariant outer fs x bs) :
    DormantRootInvariant outer fs x bs :=
  ⟨h.1,h.2.1,h.2.2.1,Nat.le_trans h.2.2.2.2 (x.rootShadow_le outer fs bs)⟩

theorem shadow_A_ordinary (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (h : ShadowRootInvariant outer fs x bs)
    (hf : 1<extendedSize outer x.bits) :
    ∃ (gs : List ExtendedFrame) (y : DormantSpec) (K : Nat), 0<K ∧
      ShadowRootInvariant gs fs y bs ∧
      Path K ⟨A,4::dormantRootWord outer fs x bs,[]⟩
        ⟨A,4::dormantRootWord gs fs y bs,[]⟩ := by
  obtain ⟨hw,he,hx,hd,hr⟩ := h
  have hfit : bval x.bits+2*extendedDemand outer 1<2^x.bits.length :=
    (extendedSafeLimit_iff outer x.bits 1).2 (by unfold extendedSize at hf; omega)
  obtain ⟨us,ys,k,hl,hp,hkind,hbudget,hcap,hiter⟩ :=
    dormant_ordinary_capacity x outer fs bs [] (by simp [GoodWord]) 1 hfit
  let y : DormantSpec := ⟨x.d,ys⟩
  have hsize : extendedSize (.double::us) ys=extendedSize outer x.bits/2 := by
    rw [extendedSize_double]
    omega
  have hcredit : y.rootCredit fs bs=x.rootCredit fs bs := by
    simp [DormantSpec.rootCredit,DormantSpec.frontier,y,hp,hbudget]
  have hres : y.rootShadow (.double::us) fs bs=x.rootShadow outer fs bs/2 := by
    simp [DormantSpec.rootShadow,reserveCapacity,ExtendedFrame.kind,FrameKind.reserve,hkind,hcredit]
  have hg : GoodWord (extendedWord outer (x.word (extendedWord fs (1::bitsL bs)))) :=
    extended_good outer (x.word_good (extended_good fs (good_one (bits_good bs))))
  have H := A_pair_of_FIter 0 k (by simpa using hiter) hg
  refine ⟨.double::us,y,15+21*2^0+k,by omega,⟨hw,he,by simpa [y,hl] using hx,?_,?_⟩,?_⟩
  · rw [show y.bits=ys by rfl,hsize]
    exact dyadic_floor_half hd hf
  · rw [show y.bits=ys by rfl,hsize,hres]
    omega
  · simpa [aWord,pairs,dormantRootWord,DormantSpec.word,y,extendedWord,List.append_assoc] using H

theorem shadow_A_activate (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (h : ShadowRootInvariant outer fs x bs)
    (hf : extendedSize outer x.bits=1) :
    ∃ (s : RecoveryShape) (ts : List ExtendedToken) (c K : Nat), 0<K ∧ s.valid ∧ s.powered ∧
      s.credit c ∧ 0<tokenReserve ts c ∧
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
  · change c≤min (extendedSize gs cs) (freshReserve gs cs) ∧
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

/-- No additional arithmetic approximation is made at the close:
the stronger dormant root has exactly this shadow threshold. -/
theorem shadow_F_close (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (hw : 0<bs.length) (he : bval bs%2=0) (hx : 0<x.bits.length)
    (hd : IsDyadic (extendedSize outer x.bits))
    (hm : 2*((extendedSize outer x.bits+1)/2)≤x.rootShadow outer fs bs) :
    ShadowRootInvariant (.double::outer) fs x bs ∧
      Path 13 (offer ((RecoveryShape.dormant outer x fs bs).state []) [1,1,2,1])
        ⟨A,4::dormantRootWord (.double::outer) fs x bs,[]⟩ := by
  have H := dormant_F_close outer fs x bs hw he hx
    (Nat.le_trans hm (x.rootShadow_le outer fs bs))
  refine ⟨⟨hw,he,hx,?_ ,?_⟩,?_⟩
  · rw [extendedSize_double]
    exact dyadic_ceil_half hd
  · rw [extendedSize_double]
    change (extendedSize outer x.bits+1)/2≤x.rootShadow outer fs bs/2
    omega
  · simpa [offer,RecoveryShape.state,dormantRootWord] using H.2

theorem shadow_E_close (fs : List ExtendedFrame) (bs : List Bool)
    (hv : (RecoveryShape.stable .e fs bs).valid)
    (hb : 2≤(RecoveryShape.stable .e fs bs).budget) :
    ShadowRootInvariant [] fs eCloseDormant bs ∧
      Path 13 (offer ((RecoveryShape.stable .e fs bs).state []) [1,1,2,1])
        ⟨A,4::dormantRootWord [] fs eCloseDormant bs,[]⟩ := by
  obtain ⟨h,path⟩ := stable_E_close_invariant fs bs hv hb
  refine ⟨⟨h.1,h.2.1,h.2.2.1,⟨0,by decide⟩,?_⟩,path⟩
  have he : eCloseDormant.frontier=.c0 := by decide
  simpa [DormantSpec.rootShadow,DormantSpec.rootCredit,he,DormantSpec.outerBudget,reserveCapacity] using h.2.2.2

#print axioms shadow_A_ordinary
#print axioms shadow_A_activate
#print axioms shadow_F_close
#print axioms shadow_E_close
end H013Separator
