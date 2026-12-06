import H013EvenMarginSafe

namespace H013Separator
open Mode

theorem reserveCapacity_twice (fs : List FrameKind) (B c : Nat)
    (h : 2*c≤B) : 2*reserveCapacity fs c≤reserveCapacity fs B := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    exact f.twice_reserve _ _ ih

/-- It suffices to track the strict margin in the innermost dormant
spec, independently of the unbounded surrounding stack. -/
theorem even_margin_from_inner (outer fs : List ExtendedFrame)
    (x : DormantSpec) (bs : List Bool) (c c0 : Nat)
    (he : c=reserveCapacity (outer.map ExtendedFrame.kind) c0)
    (hm : 2*c0≤x.budget fs bs) :
    2*c≤x.outerBudget outer fs bs := by
  rw [he]
  exact reserveCapacity_twice _ _ _ hm

#print axioms reserveCapacity_twice
#print axioms even_margin_from_inner
end H013Separator
