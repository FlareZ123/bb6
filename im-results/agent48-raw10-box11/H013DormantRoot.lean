import H013DormantBudget

namespace H013Separator
open Mode

/-- At an A4 root above a dormant activation, local service capacity
is not the latent capacity after activation. Domination by the latent
reserve is sufficient for ordinary epochs and eventual activation. -/
def DormantRootInvariant (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) : Prop :=
  0<bs.length ∧ bval bs%2=0 ∧ 0<x.bits.length ∧
  extendedSize outer x.bits≤x.outerBudget outer fs bs

def dormantRootWord (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) : List Nat :=
  extendedWord outer (x.word (extendedWord fs (1::bitsL bs)))

/-- Every safe ordinary epoch consumes one local service then adds a
doubler. Both local size and latent reserve halve, so their domination
invariant persists even though no underlying stable service is made. -/
theorem dormant_A_ordinary (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (h : DormantRootInvariant outer fs x bs)
    (hf : 1<extendedSize outer x.bits) :
    ∃ (gs : List ExtendedFrame) (y : DormantSpec) (K : Nat),
      DormantRootInvariant gs fs y bs ∧
      extendedSize gs y.bits=extendedSize outer x.bits/2 ∧
      y.outerBudget gs fs bs=x.outerBudget outer fs bs/2 ∧
      Path K ⟨A,4::dormantRootWord outer fs x bs,[]⟩
        ⟨A,4::dormantRootWord gs fs y bs,[]⟩ := by
  obtain ⟨hw,he,hx,hr⟩ := h
  let W := extendedWord fs (1::bitsL bs)
  have hg : GoodWord W := extended_good fs (good_one (bits_good bs))
  have hfit : bval x.bits+2*extendedDemand outer 1<2^x.bits.length :=
    (extendedSafeLimit_iff outer x.bits 1).2 (by unfold extendedSize at hf; omega)
  obtain ⟨us,ys,k,hu,hl,hv,hk,hiter⟩ :=
    extended_binary_range outer 1 x.bits (x.d.delimiter++W) (x.d.good hg) hfit
  let y : DormantSpec := ⟨x.d,ys⟩
  have hp : bval ys%2=bval x.bits%2 := by omega
  have hbudget : y.budget fs bs=x.budget fs bs := by
    simp [y,DormantSpec.budget,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,hl,hp]
  have hcap := hu.capacity_sub hl hv
  have hsize : extendedSize (.double::us) ys=extendedSize outer x.bits/2 := by
    rw [extendedSize_double]
    unfold extendedSize
    omega
  have hres : y.outerBudget (.double::us) fs bs=x.outerBudget outer fs bs/2 := by
    simp [DormantSpec.outerBudget,List.map_cons,ExtendedFrame.kind,
      reserveCapacity,FrameKind.reserve,hu.same_kind,hbudget]
  have hgood : GoodWord (extendedWord outer (1::(bitsL x.bits++(x.d.delimiter++W)))) :=
    extended_good outer (good_one (good_append (bits_good x.bits) (x.d.good hg)))
  have H := A_pair_of_FIter 0 k hiter hgood
  refine ⟨.double::us,y,15+21*2^0+k,⟨hw,he,by simpa [y,hl] using hx,?_⟩,hsize,hres,?_⟩
  · rw [show y.bits=ys by rfl,hsize,hres]
    omega
  · simpa [aWord,pairs,dormantRootWord,DormantSpec.word,y,W,extendedWord,List.append_assoc] using H

/-- A saturated dormant root enters a stable recovery frontier with a
positive resource for its entire pending token stack. The close marker
is kept separate: this theorem does not assert that every recovery
frontier admits an A4 close. -/
theorem dormant_A_activate (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (h : DormantRootInvariant outer fs x bs)
    (hf : extendedSize outer x.bits=1) :
    ∃ (gs : List ExtendedFrame) (cs : List Bool) (ts : List ExtendedToken) (K : Nat),
      0<cs.length ∧ bval cs%2=0 ∧
      0<tokenReserve ts (min (extendedSize gs cs) (freshReserve gs cs)) ∧ 0<K ∧
      Path K ⟨A,4::dormantRootWord outer fs x bs,[]⟩
        (offer (recoveryState x.frontier (extendedWord gs (1::bitsL cs)))
          ((ts.map ExtendedToken.word).flatten++[1,1,2,1])) := by
  obtain ⟨hw,he,hx,hr⟩ := h
  have hb : 0<x.outerBudget outer fs bs := by omega
  have hbad : 2^x.bits.length≤bval x.bits+2*extendedDemand outer 1 := by
    by_cases hsafe : bval x.bits+2*extendedDemand outer 1<2^x.bits.length
    · have H := (extendedSafeLimit_iff outer x.bits 1).1 hsafe
      unfold extendedSize at hf
      omega
    · omega
  obtain ⟨gs,cs,ts,k,hl,hp,hres,hpos,hpath⟩ :=
    dormant_activate_budget x outer fs bs [] [1,1,2,1] (by simp [GoodWord]) hx hbad hb
  let W := dormantRootWord outer fs x bs
  have hstart := path_append (A4_return W) (A100_sweep 0 W)
  have H : Path k ⟨D,W,[1,1,2,1]⟩
        (offer (recoveryState x.frontier (extendedWord gs (1::bitsL cs)))
          ((ts.map ExtendedToken.word).flatten++[1,1,2,1])) := by
    simpa [W,dormantRootWord] using hpath
  exact ⟨gs,cs,ts,23+k,by omega,by omega,by omega,by omega,
    path_append hstart H⟩

/-- The extra root-closing doubler rounds local size upwards but latent
reserve downwards. Positivity of the reserve alone does not suffice.
The exact arithmetic obligation is the extra rounding unit. -/
theorem dormant_close_budget_iff (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) :
    extendedSize (.double::outer) x.bits≤x.outerBudget (.double::outer) fs bs ↔
      2*((extendedSize outer x.bits+1)/2)≤x.outerBudget outer fs bs := by
  rw [extendedSize_double]
  simp only [DormantSpec.outerBudget,List.map_cons,ExtendedFrame.kind,reserveCapacity,FrameKind.reserve]
  omega

/-- Every saturated stable A4 root satisfying the old reserve invariant
enters the unified recovery grammar. This removes any restrictions on
the actual token kinds from the entry theorem. -/
theorem stable_A_enter_recovery (fs : List ExtendedFrame) (bs : List Bool)
    (h : ReserveInvariant fs bs) (hf : extendedSize fs bs=1) :
    ∃ (cs : List Bool) (ts : List ExtendedToken) (K : Nat),
      cs=List.replicate (bs.length+1) false ∧
      0<cs.length ∧ bval cs%2=0 ∧
      0<tokenReserve ts (min (extendedSize [] cs) (freshReserve [] cs)) ∧ 0<K ∧
      Path K ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
        (offer (recoveryState .c0 (extendedWord [] (1::bitsL cs)))
          ((ts.map ExtendedToken.word).flatten++[1,1,2,1])) := by
  obtain ⟨hw,he,hr⟩ := h
  have hbad : 2^bs.length≤bval bs+2*extendedDemand fs 1 := by
    by_cases hsafe : bval bs+2*extendedDemand fs 1<2^bs.length
    · have H := (extendedSafeLimit_iff fs bs 1).1 hsafe
      unfold extendedSize at hf
      omega
    · omega
  obtain ⟨ts,k,hkind,hpath⟩ := extended_even_exception fs bs [1,1,2,1] hw he hbad
  let cs := List.replicate (bs.length+1) false
  have hlen : 0<cs.length := by simp [cs]
  have hpar : bval cs%2=0 := by simp [cs,bval_zeros]
  have hfr : freshReserve [] cs=2^bs.length := by
    simp [freshReserve,reserveCapacity,cs]
  have hsize : extendedSize [] cs=2^bs.length := by
    have H := extendedSize_nil_even cs hlen hpar
    simp [cs,bval_zeros,Nat.pow_succ] at H
    change extendedSize [] (List.replicate (bs.length+1) false)=2^bs.length
    omega
  have hres : 0<tokenReserve ts (min (extendedSize [] cs) (freshReserve [] cs)) := by
    rw [hsize,hfr,Nat.min_self]
    unfold tokenReserve
    rw [hkind]
    omega
  let W := extendedWord fs (1::bitsL bs)
  have hstart := path_append (A4_return W) (A100_sweep 0 W)
  refine ⟨cs,ts,23+k,rfl,hlen,hpar,hres,by omega,?_⟩
  simpa [W,cs,offer,recoveryState,extendedWord,bits_zeros] using path_append hstart hpath

/-- Conditional dormant F close: the missing rounding margin is the
only arithmetic hypothesis needed for the A4 transition itself. -/
theorem dormant_F_close (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (hw : 0<bs.length) (he : bval bs%2=0) (hx : 0<x.bits.length)
    (hm : 2*((extendedSize outer x.bits+1)/2)≤x.outerBudget outer fs bs) :
    DormantRootInvariant (.double::outer) fs x bs ∧
      Path 13 ⟨F,dormantRootWord outer fs x bs,[1,1,2,1]⟩
        ⟨A,4::dormantRootWord (.double::outer) fs x bs,[]⟩ := by
  refine ⟨⟨hw,he,hx,(dormant_close_budget_iff outer fs x bs).2 hm⟩,?_⟩
  let W := dormantRootWord outer fs x bs
  have hg : GoodWord W := extended_good outer (x.word_good (extended_good fs (good_one (bits_good bs))))
  have hclose : Path 11 ⟨F,W,[1,1,2,1]⟩ ⟨C,4::1::0::W,[]⟩ := by
    simpa using ((F_close_A W).sound (show Inv ⟨F,W,[1,1,2,1]⟩ from ⟨by simp,hg⟩) []).2
  have hf : Path 2 ⟨C,4::1::0::W,[]⟩ ⟨A,4::1::0::W,[]⟩ :=
    .cons (k := 2) rfl (.nil _)
  simpa [W,dormantRootWord,extendedWord] using path_append hclose hf

#print axioms dormant_F_close
#print axioms stable_A_enter_recovery
#print axioms dormant_A_ordinary
#print axioms dormant_A_activate
#print axioms dormant_close_budget_iff
end H013Separator
