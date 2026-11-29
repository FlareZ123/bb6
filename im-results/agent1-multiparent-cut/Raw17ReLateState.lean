import LateStateClosure
import Raw17_0Lc_0Rd_0Rd_0Re_0Rf_1LeBase

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Generated.Raw17Re0LeClosed
open BB6Coverage BB6.Agent13BlankDelay

def sourceTable : PartialMachine :=
  refine (BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf_1Le.child ⟨true,true,5⟩)
    (4,true) (some ⟨false,false,4⟩)

theorem nonhalt : ∀ m, compatible sourceTable m → NeverHalts m :=
  BB6.Agent9LateStateClosure.sound sourceTable 7 48 (by decide)

theorem safe : ∀ m, compatible sourceTable m → WeightedBound 1000 m := by
  intro m hm
  exact weighted_never 1000 m (nonhalt m hm)

#print axioms safe
end BB6Generated.Raw17Re0LeClosed

namespace BB6Generated.Raw17Re1LeClosed
open BB6Coverage BB6.Agent13BlankDelay

def sourceTable : PartialMachine :=
  refine (BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf_1Le.child ⟨true,true,5⟩)
    (4,true) (some ⟨true,false,4⟩)

theorem nonhalt : ∀ m, compatible sourceTable m → NeverHalts m :=
  BB6.Agent9LateStateClosure.sound sourceTable 7 48 (by decide)

theorem safe : ∀ m, compatible sourceTable m → WeightedBound 1000 m := by
  intro m hm
  exact weighted_never 1000 m (nonhalt m hm)

#print axioms safe
end BB6Generated.Raw17Re1LeClosed
