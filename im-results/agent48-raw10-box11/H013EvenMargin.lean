import H013BoundaryWitnesses

namespace H013Separator
open Mode

/-- The extra unit in the general credit invariant is necessary for
odd activations. Even dormant creation has the strictly stronger margin. -/
theorem F2_seal_even_margin (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (c : Nat) (hc : 2≤c)
    (hB : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs)) :
    2*((FrameKind.sealed n).reserve c)≤(f2SealDormant n).budget fs bs := by
  apply Nat.le_trans _ ((f2SealDormant n).budget_lower fs bs hB)
  simp only [f2SealDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
    ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
    ExtendedFrame.actual,ExtendedFrame.kind,FrameKind.reserve,
    bval_zeros,Nat.zero_mod,if_true,List.length_replicate,Nat.add_sub_cancel,
    Nat.pow_succ,Nat.sub_zero]
  have he : 2*c-1-1=2*(c-1) := by omega
  have hh : 2^n*2*(2*c-1-1)≤2^n*2*(2*c-1) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [Nat.min_eq_right hh,he]
  rw [show 2^n*2*(2*(c-1))=4*(2^n*(c-1)) by calc
    _ = (2*2)*(2^n*(c-1)) := by ac_rfl
    _ = _ := rfl]
  omega

theorem E_even_margin (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (c : Nat) (hc : 2≤c)
    (hB : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs))
    (he : bval t.eDormant.bits%2=0) :
    2*(t.kind.reserve c)≤t.eDormant.budget fs bs := by
  apply Nat.le_trans _ (t.eDormant.budget_lower fs bs hB)
  cases t with
  | counter n =>
    simp only [ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,
      bval_zeros,Nat.zero_mod,if_true,List.length_replicate,Nat.add_sub_cancel,
      Nat.pow_succ,Nat.sub_zero]
    have h : 2*c-1-1=2*(c-1) := by omega
    rw [h,Nat.min_self]
    rw [show n+2-1=n+1 by omega,Nat.pow_succ]
    rw [show 2^n*2*(2*(c-1))=4*(2^n*(c-1)) by calc
      _ = (2*2)*(2^n*(c-1)) := by ac_rfl
      _ = _ := rfl]
    omega
  | sealed n =>
    simp only [ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,
      bval_zeros,Nat.zero_mod,if_true,List.length_replicate,Nat.add_sub_cancel,
      Nat.pow_succ,Nat.sub_zero]
    have h : 2*c-1-1=2*(c-1) := by omega
    rw [h,Nat.min_self]
    rw [show 2^n*2*(2*(c-1))=4*(2^n*(c-1)) by calc
      _ = (2*2)*(2^n*(c-1)) := by ac_rfl
      _ = _ := rfl]
    omega
  | second =>
    simp [ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]
    omega
  | first => simp [ExtendedToken.eDormant,bval] at he
  | pass => simp [ExtendedToken.eDormant,bval] at he

theorem FrameKind.twice_reserve (f : FrameKind) (B c : Nat)
    (h : 2*c≤B) : 2*f.reserve c≤f.reserve B := by
  cases f with
  | counter n =>
    simp only [FrameKind.reserve]
    have H := Nat.mul_le_mul_left (2^n) (show 2*(c-1)≤B-1 by omega)
    rw [Nat.mul_left_comm] at H
    exact H
  | sealed n =>
    simp only [FrameKind.reserve]
    have H := Nat.mul_le_mul_left (2^n) (show 2*(c-1)≤B-1 by omega)
    rw [Nat.mul_left_comm] at H
    exact H
  | double => simp [FrameKind.reserve]; omega
  | pass => simp [FrameKind.reserve]; omega

theorem even_margin_restore (t : ExtendedToken) (outer fs : List ExtendedFrame)
    (x : DormantSpec) (bs : List Bool) (c : Nat)
    (h : 2*c≤x.outerBudget outer fs bs) :
    2*t.kind.reserve c≤x.outerBudget (t.restoreFrame::outer) fs bs := by
  simpa [DormantSpec.outerBudget,reserveCapacity,t.restore_kind] using
    t.kind.twice_reserve (x.outerBudget outer fs bs) c h

/-- Once an even dormant register retains two credits, its terminal
close is safe, regardless of the q=1 rounding case. -/
theorem even_margin_close (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (c : Nat) (hv : (RecoveryShape.dormant outer x fs bs).valid)
    (hd : IsDyadic (extendedSize outer x.bits)) (hc : (RecoveryShape.dormant outer x fs bs).credit c)
    (hp : 0<c) (he : bval x.bits%2=0) (hm : 2*c≤x.outerBudget outer fs bs) :
    ShadowRootInvariant (.double::outer) fs x bs ∧
      Path 13 (offer ((RecoveryShape.dormant outer x fs bs).state []) closeWord)
        ⟨A,4::dormantRootWord (.double::outer) fs x bs,[]⟩ := by
  apply shadow_F_close outer fs x bs hv.1 hv.2.1 hv.2.2 hd
  have hsh : x.rootShadow outer fs bs=x.outerBudget outer fs bs := by
    simp [DormantSpec.rootShadow,DormantSpec.rootCredit,DormantSpec.frontier,he,DormantSpec.outerBudget]
  rw [hsh]
  obtain ⟨c0,heq,hb,hmargin⟩ := hc
  by_cases hq : extendedSize outer x.bits=1
  · rw [hq]; omega
  · have hpos : 0<extendedSize outer x.bits := by unfold extendedSize; omega
    have H := hmargin.2 (by omega)
    obtain ⟨j,hj⟩ := hd
    cases j with
    | zero => simp at hj; contradiction
    | succ j =>
      have hround : 2*((extendedSize outer x.bits+1)/2)=extendedSize outer x.bits := by
        rw [hj,Nat.pow_succ]; omega
      rw [hround]
      omega

#print axioms F2_seal_even_margin
#print axioms E_even_margin
#print axioms FrameKind.twice_reserve
#print axioms even_margin_close
end H013Separator
