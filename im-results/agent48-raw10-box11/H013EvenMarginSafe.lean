import H013EvenMargin

namespace H013Separator
open Mode

theorem even_margin_safe (outer fs gs : List ExtendedFrame)
    (x y : DormantSpec) (bs : List Bool) (c : Nat)
    (hkind : gs.map ExtendedFrame.kind=outer.map ExtendedFrame.kind)
    (hb : y.budget fs bs=x.budget fs bs)
    (hm : 2*c≤x.outerBudget outer fs bs) :
    2*(c/2)≤y.outerBudget (.double::gs) fs bs := by
  have hres : y.outerBudget (.double::gs) fs bs=x.outerBudget outer fs bs/2 := by
    simp [DormantSpec.outerBudget,reserveCapacity,ExtendedFrame.kind,FrameKind.reserve,hkind,hb]
  rw [hres]
  omega

#print axioms even_margin_safe
end H013Separator
