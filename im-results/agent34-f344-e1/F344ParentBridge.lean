import F344DeepJoin
import F0Join

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent34F344ParentIntegration

open BB6Coverage

/-- The F344 deep-parent's selected E1=0LB table is exactly the E1 branch
    used as the sole premise of Agent34's E1/F0 conditional parent joins. -/
theorem p7_table_eq_e1 :
    BB6.Agent50F344DeepParent.p7 =
      BB6.Agent34F344E1.e1Table ⟨false,false,1⟩ := by
  funext s
  rcases s with ⟨q,b⟩
  cases q <;> cases b <;> rfl

/-- Transport the accepted F344 p7 bound to the E1Join premise. -/
theorem p7_bound_as_e1 : BB6.Agent34F344E1.Join.P7Bound := by
  intro m hm
  have hp : compatible BB6.Agent50F344DeepParent.p7 m := by
    rw [← p7_table_eq_e1]
    exact hm
  exact BB6.Agent50F344DeepJoin.p7_bound m hp

/-- The full five-hole Raw0 p5 parent has no residuals at weighted bound 7014. -/
theorem p5_bound :
    ∀ m, compatible BB6.Agent34F344F0.Join.p5 m → WeightedBound 7014 m :=
  BB6.Agent34F344F0.Join.p5_of_p7 p7_bound_as_e1

#print axioms BB6.Agent34F344E1.Join.p6_bound
#print axioms BB6.Agent34F344F0.Join.p5_bound
#print axioms BB6.Agent34F344F0.Join.p5_of_p7
#print axioms BB6.Agent50F344DeepJoin.p7_bound
#print axioms p7_table_eq_e1
#print axioms p7_bound_as_e1
#print axioms p5_bound

end BB6.Agent34F344ParentIntegration
