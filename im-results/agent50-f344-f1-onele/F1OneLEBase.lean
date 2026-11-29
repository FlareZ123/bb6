import Raw133Base
import Raw131Adapter
import FARCheck
import NGramCertificate
import FastBiDFA
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot

theorem fromCodes_nohalt (xs : List Nat) : weightedTNFNoAssignedHalt (FAR.fromCodes xs) := by
  intro s
  rcases s with ⟨q,a⟩
  unfold FAR.fromCodes
  split
  next n h => split <;> simp

theorem close (xs : List Nat) (t : Cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (hc : check 7014 (FAR.fromCodes xs) 6 t = true)
    (hr : residuals (FAR.fromCodes xs) 6 t = []) :
    ∀ m, compatible (FAR.fromCodes xs) m → WeightedBound 7014 m := by
  intro m hm
  apply bound_of_residuals 7014 7014 _ 6 t (by decide) (by decide) (support6 _) hf (fromCodes_nohalt xs) hc _ m (compatible_quotient_of_compatible _ _ hm)
  simp [hr]
end BB6.Agent50F344F1
