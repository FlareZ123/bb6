import H013RecoveryPower
import H013DormantRoot

namespace H013Separator
open Mode

/-- Direct root closing transitions. These do not ask for a
normalization of the stable tail. -/
theorem F_close_root (W : List Nat) :
    Path 13 ⟨F,W,[1,1,2,1]⟩ ⟨A,4::1::0::W,[]⟩ := by
  exact .cons (k := 2) rfl
    (.cons (k := 4) rfl (.cons (k := 3) rfl
      (.cons (k := 2) rfl (.cons (k := 2) rfl (.nil _)))))

theorem F2_close_root (W : List Nat) :
    Path 16 ⟨F,W,[2,1,1,2,1]⟩ ⟨A,4::1::5::W,[]⟩ := by
  exact .cons (k := 5) rfl
    (.cons (k := 4) rfl (.cons (k := 3) rfl
      (.cons (k := 2) rfl (.cons (k := 2) rfl (.nil _)))))

theorem E_close_root (W : List Nat) :
    Path 13 ⟨E,W,[1,1,2,1]⟩ ⟨A,4::1::4::W,[]⟩ := by
  exact .cons (k := 2) rfl
    (.cons (k := 4) rfl (.cons (k := 3) rfl
      (.cons (k := 2) rfl (.cons (k := 2) rfl (.nil _)))))

/-- In a powered dormant shape the general rounding gap occurs
only at local size one. Otherwise the exact sufficient inequality
is simply domination before closing. -/
theorem powered_close_iff (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (h : IsDyadic (extendedSize outer x.bits)) :
    extendedSize (.double::outer) x.bits≤x.outerBudget (.double::outer) fs bs ↔
      (if extendedSize outer x.bits=1 then 2 else extendedSize outer x.bits)≤x.outerBudget outer fs bs := by
  rw [dormant_close_budget_iff]
  obtain ⟨k,hk⟩ := h
  rw [hk]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos k
    have hh : (2^k*2+1)/2=2^k := by omega
    rw [hh]
    have hne : 2^k*2≠1 := by omega
    simp only [if_neg hne]
    omega

theorem stable_F_close_invariant (fs : List ExtendedFrame) (bs : List Bool)
    (hvalid : (RecoveryShape.stable .f fs bs).valid)
    (hfit : 0<(RecoveryShape.stable .f fs bs).budget) :
    ReserveInvariant (.double::fs) bs ∧
      Path 13 (offer ((RecoveryShape.stable .f fs bs).state []) [1,1,2,1])
        ⟨A,4::extendedWord (.double::fs) (1::bitsL bs),[]⟩ := by
  refine ⟨fresh_close_invariant fs bs hvalid.1 hvalid.2 ?_,?_⟩
  · have H := Nat.min_le_right (extendedSize fs bs) (freshReserve fs bs)
    change 0<min (extendedSize fs bs) (freshReserve fs bs) at hfit
    omega
  · simpa [RecoveryShape.state,recoveryState,offer,extendedWord] using
      F_close_root (extendedWord fs (1::bitsL bs))

/-- The extra zero-width sealed frame costs one unit of the doubled
reserve. The positive half-bottom reserve pays exactly that unit. -/
theorem stable_F2_close_invariant (fs : List ExtendedFrame) (bs : List Bool)
    (hvalid : (RecoveryShape.stable .f2 fs bs).valid)
    (hfit : 0<(RecoveryShape.stable .f2 fs bs).budget) :
    ReserveInvariant (.sealed []::fs) bs ∧
      Path 16 (offer ((RecoveryShape.stable .f2 fs bs).state []) [1,1,2,1])
        ⟨A,4::extendedWord (.sealed []::fs) (1::bitsL bs),[]⟩ := by
  have hw := hvalid.1
  have he := hvalid.2
  have hr : 0<freshReserve fs bs := by
    have H := Nat.min_le_right (extendedSize fs bs) (freshReserve fs bs)
    change 0<min (extendedSize fs bs) (freshReserve fs bs) at hfit
    omega
  refine ⟨⟨hw,he,?_⟩,?_⟩
  · have H := freshReserve_fresh fs bs hw hr
    have Hs := extendedSize_sealed [] fs bs
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul,bval,Nat.add_zero] at Hs
    rw [Hs]
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul,bval,Nat.add_zero,
      List.map_cons,ExtendedFrame.kind,reserveCapacity,FrameKind.reserve]
    omega
  · simpa [RecoveryShape.state,recoveryState,offer,extendedWord,sealBlock] using
      F2_close_root (extendedWord fs (1::bitsL bs))

def eCloseDormant : DormantSpec := ⟨.bare,[false]⟩

/-- E closing produces a width-one dormant register. Two units of
stable budget suffice for the next saturated A root. -/
theorem stable_E_close_invariant (fs : List ExtendedFrame) (bs : List Bool)
    (hvalid : (RecoveryShape.stable .e fs bs).valid)
    (hfit : 2≤(RecoveryShape.stable .e fs bs).budget) :
    DormantRootInvariant [] fs eCloseDormant bs ∧
      Path 13 (offer ((RecoveryShape.stable .e fs bs).state []) [1,1,2,1])
        ⟨A,4::dormantRootWord [] fs eCloseDormant bs,[]⟩ := by
  have hw := hvalid.1
  have he := hvalid.2
  refine ⟨⟨hw,he,by decide,?_⟩,?_⟩
  · have H := E_dormant_budget .second fs bs
    change 2≤min (extendedSize fs bs) (freshReserve fs bs) at hfit
    have hp : 0<(ExtendedToken.second.kind).reserve (min (extendedSize fs bs) (freshReserve fs bs)) := by
      simp [ExtendedToken.kind,FrameKind.reserve]; omega
    have hb := H hp
    change 1≤(ExtendedToken.second.eDormant).budget fs bs
    simp [ExtendedToken.kind,FrameKind.reserve] at hb
    omega
  · simpa [RecoveryShape.state,recoveryState,offer,dormantRootWord,eCloseDormant,DormantSpec.word,
      extendedWord,ActivationKind.delimiter,bitsL] using E_close_root (extendedWord fs (1::bitsL bs))

#print axioms powered_close_iff
#print axioms stable_F_close_invariant
#print axioms stable_F2_close_invariant
#print axioms stable_E_close_invariant
end H013Separator
