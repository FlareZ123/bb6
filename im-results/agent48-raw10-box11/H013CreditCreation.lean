import H013CreditArithmetic

namespace H013Separator
open Mode

/-- The conservative credit is an independent shadow ledger. It is
not reset to the actual (possibly larger) budget after each step.
The dormant case retains the credit *before* outer frames so that
exceptional activation can release those frames back into the stack. -/
def RecoveryShape.credit (s : RecoveryShape) (c : Nat) : Prop :=
  match s with
  | .stable q fs bs =>
      let B := min (extendedSize fs bs) (freshReserve fs bs)
      c≤B ∧ ((q=.e ∨ q=.f2) → 2*c≤B+1)
  | .dormant outer x fs bs =>
      ∃ c0, c=reserveCapacity (outer.map ExtendedFrame.kind) c0 ∧
        2*c0≤x.budget fs bs+1 ∧
        CreditMargin (x.outerBudget outer fs bs) c (extendedSize outer x.bits)

theorem RecoveryShape.credit_le {s : RecoveryShape} {c : Nat}
    (h : s.credit c) (hc : 0<c) : c≤s.budget := by
  cases s with
  | stable q fs bs => exact h.1
  | dormant outer x fs bs =>
    obtain ⟨c0,he,hb,hm⟩ := h
    exact hm.le hc

theorem dormant_credit_seed {x : DormantSpec} {fs : List ExtendedFrame}
    {bs : List Bool} {c : Nat}
    (h : CreditMargin (x.budget fs bs) c (extendedSize [] x.bits)) :
    (RecoveryShape.dormant [] x fs bs).credit c := by
  exact ⟨c,rfl,h.1,h⟩

theorem CreditMargin.mono {B B' c q : Nat} (h : CreditMargin B c q)
    (hb : B≤B') : CreditMargin B' c q := by
  refine ⟨by have H := h.1; omega,?_⟩
  intro hq
  exact Nat.le_trans (h.2 hq) hb

theorem ExtendedFrame.actual_mono (f : ExtendedFrame) {s t : Nat} (h : s≤t) :
    f.actual s≤f.actual t := by
  cases f <;> simp only [ExtendedFrame.actual]
  all_goals first | exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _ | omega

theorem DormantSpec.futureSize_mono (x : DormantSpec) {s t : Nat} (h : s≤t) :
    x.futureSize s≤x.futureSize t :=
  (x.d.frame x.bits).actual_mono (Nat.sub_le_sub_right h _)

theorem DormantSpec.futureFresh_mono (x : DormantSpec) {s t : Nat} (h : s≤t) :
    x.futureFresh s≤x.futureFresh t :=
  (x.d.frame x.bits).kind.reserve_mono h

theorem DormantSpec.budget_lower (x : DormantSpec) (fs : List ExtendedFrame)
    (bs : List Bool) {s : Nat} (hs : s≤min (extendedSize fs bs) (freshReserve fs bs)) :
    min (x.futureSize s) (x.futureFresh s)≤x.budget fs bs := by
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..)
      (x.futureSize_mono (Nat.le_trans hs (Nat.min_le_left ..))),
    Nat.le_trans (Nat.min_le_right ..)
      (x.futureFresh_mono (Nat.le_trans hs (Nat.min_le_right ..)))⟩

private theorem scale_credit (p c : Nat) (hc : 2≤c) :
    CreditMargin (4*(p*(c-1))) (p*(c-1)) (2*p) := by
  have hp := Nat.mul_le_mul_left p (show 1≤c-1 by omega)
  simp only [Nat.mul_one] at hp
  refine ⟨by omega,?_⟩
  intro h
  omega

private theorem scale_credit_small (p c : Nat) (hc : 2≤c) :
    CreditMargin (4*(p*(c-1))) (p*(c-1)) p := by
  have hp := Nat.mul_le_mul_left p (show 1≤c-1 by omega)
  simp only [Nat.mul_one] at hp
  refine ⟨by omega,?_⟩
  intro h
  omega

/-- Creation from an E frontier retains a second copy of the
shadow credit (up to one rounding unit) and enough local reserve
for every dormant register with capacity larger than one. -/
theorem E_dormant_credit (t : ExtendedToken) (fs : List ExtendedFrame)
    (bs : List Bool) (c : Nat) (hc : 2≤c)
    (hB : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs)) :
    (RecoveryShape.dormant [] t.eDormant fs bs).credit (t.kind.reserve c) := by
  apply dormant_credit_seed
  apply CreditMargin.mono _ (t.eDormant.budget_lower fs bs hB)
  cases t with
  | counter n =>
    have hq := extendedSize_nil_low ((ExtendedToken.counter n).eDormant.bits)
      (by simp [ExtendedToken.eDormant]) (by simp [ExtendedToken.eDormant,bval_zeros])
    rw [hq]
    simp only [ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,
      bval_zeros,Nat.zero_mod,if_true,List.length_replicate,Nat.add_sub_cancel,
      Nat.pow_succ,Nat.sub_zero]
    have he : 2*c-1-1=2*(c-1) := by omega
    rw [he,Nat.min_self]
    rw [show n+2-1=n+1 by omega,Nat.pow_succ]
    rw [show 2^n*2*(2*(c-1))=4*(2^n*(c-1)) by calc
      _ = (2*2)*(2^n*(c-1)) := by ac_rfl
      _ = _ := rfl]
    simpa [Nat.mul_comm] using scale_credit (2^n) c hc
  | sealed n =>
    have hq := extendedSize_nil_low ((ExtendedToken.sealed n).eDormant.bits)
      (by simp [ExtendedToken.eDormant]) (by simp [ExtendedToken.eDormant,bval_zeros])
    rw [hq]
    simp only [ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,
      bval_zeros,Nat.zero_mod,if_true,List.length_replicate,Nat.add_sub_cancel,
      Nat.pow_succ,Nat.sub_zero]
    have he : 2*c-1-1=2*(c-1) := by omega
    rw [he,Nat.min_self]
    rw [show 2^n*2*(2*(c-1))=4*(2^n*(c-1)) by calc
      _ = (2*2)*(2^n*(c-1)) := by ac_rfl
      _ = _ := rfl]
    exact scale_credit_small (2^n) c hc
  | second =>
    have hq : extendedSize [] (ExtendedToken.second.eDormant.bits)=1 := by decide
    rw [hq]
    simp [CreditMargin,ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.evenFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]
    omega
  | first =>
    have hq : extendedSize [] (ExtendedToken.first.eDormant.bits)=1 := by decide
    rw [hq]
    simp [CreditMargin,ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.oddFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]
    omega
  | pass =>
    have hq : extendedSize [] (ExtendedToken.pass.eDormant.bits)=1 := by decide
    rw [hq]
    simp [CreditMargin,ExtendedToken.eDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,ActivationKind.oddFrame,ActivationKind.demand,
      ExtendedFrame.actual,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]
    omega

theorem F2_seal_credit (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (c : Nat) (hc : 2≤c)
    (hB : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs)) :
    (RecoveryShape.dormant [] (f2SealDormant n) fs bs).credit ((FrameKind.sealed n).reserve c) := by
  apply dormant_credit_seed
  apply CreditMargin.mono _ ((f2SealDormant n).budget_lower fs bs hB)
  have hq := extendedSize_nil_low ((f2SealDormant n).bits)
      (by simp [f2SealDormant]) (by simp [f2SealDormant,bval_zeros])
  rw [hq]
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
  exact scale_credit_small (2^n) c hc

theorem F2_pass_credit (fs : List ExtendedFrame) (bs : List Bool)
    (c : Nat) (hc : 2≤c)
    (hB : 2*c-1≤min (extendedSize fs bs) (freshReserve fs bs)) :
    (RecoveryShape.dormant [] f2PassDormant fs bs).credit (FrameKind.pass.reserve c) := by
  apply dormant_credit_seed
  apply CreditMargin.mono _ (f2PassDormant.budget_lower fs bs hB)
  have hq : extendedSize [] f2PassDormant.bits=1 := by decide
  rw [hq]
  simp [CreditMargin,f2PassDormant,DormantSpec.futureSize,DormantSpec.futureFresh,
    ActivationKind.frame,ActivationKind.oddFrame,ActivationKind.demand,
    ExtendedFrame.actual,ExtendedFrame.kind,FrameKind.reserve,bval]
  omega

#print axioms E_dormant_credit
#print axioms F2_seal_credit
#print axioms F2_pass_credit
end H013Separator
