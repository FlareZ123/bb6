import Box27D12AcceptedJoin
import Box27Orbit14V03Source
import Box27Orbit14V04Source
import Box27Orbit14V18Source
import Box27Orbit14V20Source

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27CanonicalAfter14V03V04V20
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent49.Box27CanonicalFrontier (canonicalKeys)
open BB6.Agent49.Box27CanonicalD12Reduction (ChildBound liftBound)
open BB6.Agent48.Box27D12V19Canonical120 (remaining120)
open BB6.Agent13.Box17 (decode)

def remaining117 (d v : Fin 25) : Bool :=
  remaining120 d v && !decide (d = 14 ∧ (v = 3 ∨ v = 4 ∨ v = 20))

theorem remainingCount117 :
    (canonicalKeys.filter (fun (d,v) => remaining117 d v)).length = 117 := by
  decide

/-- The 120-key conditional quotient now consumes the three independently
    source-accepted D0=14 children 14/3, 14/4 and 14/20. The four D0=12
    children and 14/18 are discharged from their exact source modules. -/
theorem cover_iff_remaining117 (B : Nat) (hB : 1687 ≤ B) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remaining117 d v = true → ChildBound B d v) := by
  have h02 : ChildBound 255 12 2 :=
    BB6.Agent49.Box27Child12V02.source_bound
  have h04 : ChildBound 255 12 4 :=
    BB6.Agent49.Box27Orbit12V04.source_bound
  have h18 : ChildBound 255 12 18 :=
    BB6.Agent49.Box27Orbit12V18.source_bound
  have h1418 : ChildBound 255 14 18 :=
    BB6.Agent49.Box27Orbit14V18.source_bound
  have h120 := BB6.Agent49.Box27D12AcceptedJoin.cover_iff_remaining120_of_accepted
    B hB h02 h04 h18 h1418
  constructor
  · intro h d v hr
    have hr120 : remaining120 d v = true := by
      simp [remaining117] at hr
      exact hr.1
    exact (h120.mp h) d v hr120
  · intro h
    apply h120.mpr
    intro d v hr120
    by_cases h03 : d = 14 ∧ v = 3
    · rcases h03 with ⟨rfl,rfl⟩
      exact liftBound B 879 (by omega) 14 3
        BB6.Agent49.Box27Orbit14V03.source_bound
    · by_cases h04' : d = 14 ∧ v = 4
      · rcases h04' with ⟨rfl,rfl⟩
        exact liftBound B 255 (by omega) 14 4
          BB6.Agent49.Box27Orbit14V04.source_bound
      · by_cases h20 : d = 14 ∧ v = 20
        · rcases h20 with ⟨rfl,rfl⟩
          exact liftBound B 262 (by omega) 14 20
            BB6.Agent49.Box27Orbit14V20.source_bound
        · exact h d v (by simp [remaining117, hr120, h03, h04', h20])

#print axioms remainingCount117
#print axioms cover_iff_remaining117
end BB6.Agent49.Box27CanonicalAfter14V03V04V20
