import Raw45ZipHybrid
import Symmetry
set_option maxRecDepth 100000
namespace BB6.Agent24Raw45SwapWeighted
open BB6Coverage BB6.Agent13BlankDelay

/-- Relabel the two unused-state names while fixing A,B,C,D and the blank root. -/
def swap : Fin 6 → Fin 6 := fun q => if q=4 then 5 else if q=5 then 4 else q
theorem swap_inv (q : Fin 6) : swap (swap q) = q := by
  have h : ∀ q : Fin 6, swap (swap q) = q := by decide +kernel
  exact h q

def swapEF : StatePerm := ⟨swap,swap,swap_inv,swap_inv⟩
def swapPartial (p : PartialMachine) : PartialMachine := fun s =>
  (p (swap s.1,s.2)).map (Option.map (renameMove swapEF))

private theorem swapMove_inv (mv : Move) : renameMove swapEF (renameMove swapEF mv) = mv := by
  cases mv with
  | mk w r q => simp [renameMove,swapEF,swap_inv]

private theorem swapCompatible (p : PartialMachine) (m : Machine)
    (hm : compatible (swapPartial p) m) : compatible p (renameTable swapEF m) := by
  intro s t ht
  rcases s with ⟨q,a⟩
  have h : swapPartial p (swap q,a) = some (t.map (renameMove swapEF)) := by
    simp [swapPartial,swap_inv,ht]
  have h' := hm _ _ h
  change (m (swap q,a)).map (renameMove swapEF) = t
  rw [h']
  cases t <;> simp [swapMove_inv]

/-- Exact weighted transport, including all possible incoming blank delays. -/
theorem swapCover {B : Nat} {p : PartialMachine}
    (hf : swapPartial p initialSlot = some (some ⟨true,true,1⟩))
    (cv : Cover (WeightedBound B) p) : Cover (WeightedBound B) (swapPartial p) :=
  .leaf _ (by
    intro m hm k d hk hd
    have hc := swapCompatible p m hm
    have ht := firstOne_terminal (swapPartial p) hf m hm
    obtain ⟨s,hp⟩ := (mem_delays_iff ht).mp hd
    have hp' : TerminalPath (zeroNext (renameTable swapEF m)) (swapEF.forward s) d 0 := by
      have H := renamed_path swapEF m hp
      change TerminalPath (zeroNext (renameTable swapEF m)) (swapEF.forward s) d (swapEF.forward 0) at H
      exact H
    have hd' := (mem_delays_iff (terminal_zero_next hp')).mpr ⟨_,hp'⟩
    have hh := relabeled_A_haltsAt swapEF m k
    change HaltsAfter (renameTable swapEF m) k ↔ HaltsAfter m k at hh
    exact cv.sound _ hc k d (hh.mpr hk) hd')

#print axioms swapCover
end BB6.Agent24Raw45SwapWeighted
