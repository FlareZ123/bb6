import F344Entry
import F344DeepParent

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344DeepJoin
open BB6Coverage BB6.Agent13BlankDelay

theorem f344_table_eq : BB6.Agent50F344DeepParent.f344 = BB6.Agent7F344Controller.table :=
  BB6.Agent50F344DeepCert.same_sound _ _ (by decide)

theorem f344_never : BB6.Agent50F344DeepParent.F344Never := by
  intro m hm
  rw [f344_table_eq] at hm
  exact BB6.Agent50F344Finite.f344_never m hm

theorem p7_bound : ∀ m, compatible BB6.Agent50F344DeepParent.p7 m → WeightedBound 7014 m :=
  BB6.Agent50F344DeepParent.p7_bound f344_never

theorem p8_bound : ∀ m, compatible BB6.Agent50F344DeepParent.p8 m → WeightedBound 7014 m :=
  BB6.Agent50F344DeepParent.p8_bound f344_never

#print axioms f344_table_eq
#print axioms f344_never
#print axioms p7_bound
#print axioms p8_bound
end BB6.Agent50F344DeepJoin
