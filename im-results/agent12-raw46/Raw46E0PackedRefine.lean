import R461LEK20Root
import R461REK8Root
import R461REK10Root
import Raw46_1LeBase
import Raw46_1ReBase
import Raw131Adapter

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46E0Packed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent31ThreeHole

/-- C1=1LE: 10 exact immediate cycles and the certified E0=1RC branch. -/
def leCut : Cut := .split 7 (4,false) (byCutMove [
  .unresolved, .closed (.cycle 16 1 false (-2)), .closed (.cycle 9 1 false (-1)),
  .closed (.cycle 8 1 false (-2)), .closed (.cycle 7 1 false (-1)), .unresolved,
  .unresolved, .unresolved, .closed (.cycle 6 2 false 0), .closed (.cycle 10 1 false 0),
  .unresolved, .unresolved, .unresolved, .unresolved, .closed (.cycle 11 1 false (-1)),
  .closed (.cycle 8 1 false (-2)), .closed (.cycle 7 1 false (-1)), .unresolved,
  .unresolved, .unresolved, .bounded BB6.Agent12Packed.R461LEK20.parent 120000 BB6.Agent12Packed.R461LEK20.safe, .closed (.cycle 5 3 false 1), .unresolved, .unresolved])

/-- C1=1RE: 5 exact immediate cycles and the certified E0=0RC,0RE branches. -/
def reCut : Cut := .split 7 (4,false) (byCutMove [
  .unresolved, .unresolved, .closed (.cycle 6 2 true 0), .closed (.cycle 10 1 false 0),
  .unresolved, .unresolved, .unresolved, .unresolved, .bounded BB6.Agent12Packed.R461REK8.parent 120000 BB6.Agent12Packed.R461REK8.safe, .closed (.cycle 14 1 false 0),
  .bounded BB6.Agent12Packed.R461REK10.parent 120000 BB6.Agent12Packed.R461REK10.safe, .unresolved, .unresolved, .unresolved, .unresolved, .closed (.cycle 10 1 false 0),
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .closed (.cycle 9 7 true 1),
  .unresolved, .unresolved])

def leFrontier := residuals BB6.Agent1Raw46_1Le.parent 5 leCut
def reFrontier := residuals BB6.Agent1Raw46_1Re.parent 5 reCut

theorem leChecked : check 120000 BB6.Agent1Raw46_1Le.parent 5 leCut = true := by decide
theorem reChecked : check 120000 BB6.Agent1Raw46_1Re.parent 5 reCut = true := by decide
theorem leCount : leFrontier.length = 13 := by decide
theorem reCount : reFrontier.length = 17 := by decide
theorem leMass : openMass 6 5 leCut = 126953125 := by decide
theorem reMass : openMass 6 5 reCut = 166015625 := by decide

theorem le_refine (T : Nat) (hT : 120000 ≤ T)
    (hrest : ∀ e ∈ leFrontier, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible BB6.Agent1Raw46_1Le.parent m) : WeightedBound T m := by
  exact bound_of_residuals 120000 T BB6.Agent1Raw46_1Le.parent 5 leCut hT (by decide)
    BB6.Agent1Raw46_1Le.parent_support BB6.Agent1Raw46_1Le.parent_root BB6.Agent1Raw46_1Le.parent_nohalt leChecked hrest m
    (BB6.Agent1Raw46_1Le.compatible_quotient_of_compatible _ m hm)

theorem re_refine (T : Nat) (hT : 120000 ≤ T)
    (hrest : ∀ e ∈ reFrontier, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible BB6.Agent1Raw46_1Re.parent m) : WeightedBound T m := by
  exact bound_of_residuals 120000 T BB6.Agent1Raw46_1Re.parent 5 reCut hT (by decide)
    BB6.Agent1Raw46_1Re.parent_support BB6.Agent1Raw46_1Re.parent_root BB6.Agent1Raw46_1Re.parent_nohalt reChecked hrest m
    (BB6.Agent1Raw46_1Re.compatible_quotient_of_compatible _ m hm)

#print axioms le_refine
#print axioms re_refine
end BB6.Agent12Raw46E0Packed
