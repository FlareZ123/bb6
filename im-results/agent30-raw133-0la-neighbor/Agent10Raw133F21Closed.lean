import Agent10Raw133F21
import F21AlternatingOdometer
import F21MixedRadixProof
import F21ThreeTokenProof

namespace BB6.Agent10Raw133F21
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0

def solved : List PartialMachine :=
  [BB6.Agent10F21Pair.p0, BB6.Agent10F21Pair.p1,
   BB6.Agent10F21Mixed.p0, BB6.Agent10F21Mixed.p1, BB6.Agent10F21Tokens.p]

/-- Every residual occurrence in the accepted receiving cut is an exact
literal from the five newly proved nonhalting roots. -/
theorem solved_exact :
    remainingTables.all (fun t => solved.any (fun u => tableOK t u)) = true := by decide +kernel

theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h|h|h
  · subst t
    exact BB6.Agent10F21Pair.p0_cover _
  · subst t
    exact BB6.Agent10F21Pair.p1_cover _
  · subst t
    exact BB6.Agent10F21Mixed.p0_cover _
  · subst t
    exact BB6.Agent10F21Mixed.p1_cover _
  · subst t
    exact BB6.Agent10F21Tokens.cover _

theorem remaining_closed : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t := by
  intro t ht
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp solved_exact t ht)
  rw [tableOK_sound _ _ he]
  exact solved_cover u hu

theorem cover : Cover (WeightedBound 1000000) parent :=
  cover_of_remaining remaining_closed
#print axioms solved_exact
#print axioms remaining_closed
#print axioms cover
end BB6.Agent10Raw133F21
