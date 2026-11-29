import Agent46CanonicalCut
import FastFAR
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131Complete
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot

theorem codes_nohalt (xs : List Nat) : weightedTNFNoAssignedHalt (fromCodes xs) := by
  intro s
  rcases s with ⟨q,a⟩
  unfold fromCodes
  split <;> simp
  split <;> simp

theorem compatible_quotient (p : PartialMachine) (m : Machine) (hm : compatible p m) :
    TNFQuotientCompatible p m := by
  let e : StatePerm := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  refine ⟨e,rfl,?_⟩
  have he : renameTable e m = m := by
    funext s
    rcases s with ⟨q,b⟩
    unfold renameTable
    change (m (q,b)).map (renameMove e) = m (q,b)
    cases h : m (q,b) with
    | none => rfl
    | some mv => cases mv <;> rfl
  rw [he]
  exact hm

def farCut (B : Nat) (p : PartialMachine) (C : Data d) (h : C.fastValid p = true) : Cut :=
  .bounded p B (fun m hm => weighted_never B m (C.sound p (C.fastValid_sound p h) m hm))

def farCutRef (B : Nat) (p : PartialMachine) (C : Data d) (h : C.fastValid (reflectPartial p) = true) : Cut :=
  .bounded p B (fun m hm => weighted_never B m
    (reflectNever m (C.sound (reflectPartial p) (C.fastValid_sound (reflectPartial p) h)
      (reflectTable m) (reflectCompatible p m hm))))

theorem complete (B : Nat) (xs : List Nat) (t : Cut)
    (hf : fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (hc : check B (fromCodes xs) 6 t = true)
    (he : residuals (fromCodes xs) 6 t = []) :
    ∀ m, compatible (fromCodes xs) m → WeightedBound B m := by
  intro m hm
  rcases sound B (fromCodes xs) 6 t (by decide) (support6 _) hf (codes_nohalt xs) hc m
    (compatible_quotient _ m hm) with h | ⟨e,hmem,_⟩
  · exact h
  · rw [he] at hmem
    simp at hmem

#print axioms complete
end BB6.Agent46Raw131Complete
