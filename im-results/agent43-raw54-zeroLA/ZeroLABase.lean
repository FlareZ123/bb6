import Agent46CompleteCut
import CanonicalFrontier
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54ZeroLA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent31ThreeHole

theorem complete (B : Nat) (p : PartialMachine) (t : Cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hn : weightedTNFNoAssignedHalt p)
    (hc : check B p 6 t = true) (he : closedCut 6 t = true)
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  rcases sound B p 6 t (by decide) (BB6.Agent50TNFPilot.support6 p) hf hn hc m (BB6.Agent47CanonicalFrontier.compatible_quotient hm) with h | ⟨e,he',_⟩
  · exact h
  · rw [residuals_empty_of_closedCut he] at he'
    simp at he'

#print axioms complete
end BB6.Agent43.Raw54ZeroLA

namespace BB6.Agent43.Raw54ZeroLA
open BB6Coverage BB6.Agent13BlankDelay

theorem codes_nohalt (xs : List Nat) : weightedTNFNoAssignedHalt (FAR.fromCodes xs) := by
  intro s
  rcases s with ⟨q,a⟩
  unfold FAR.fromCodes
  split
  · split <;> simp

#print axioms codes_nohalt
end BB6.Agent43.Raw54ZeroLA
