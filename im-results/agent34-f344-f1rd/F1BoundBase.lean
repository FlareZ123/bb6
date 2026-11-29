import F1OneLEBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot

theorem close_at (B : Nat) (xs : List Nat) (t : Cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (hc : check B (FAR.fromCodes xs) 6 t = true)
    (hr : residuals (FAR.fromCodes xs) 6 t = []) :
    ∀ m, compatible (FAR.fromCodes xs) m → WeightedBound B m := by
  intro m hm
  apply bound_of_residuals B B _ 6 t (Nat.le_refl B) (by decide) (support6 _) hf (fromCodes_nohalt xs) hc _ m (compatible_quotient_of_compatible _ _ hm)
  simp [hr]
end BB6.Agent50F344F1
