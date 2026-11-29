import Raw44B10LAC10LEClosedAssembled
import WeightedTNF

namespace BB6.Agent16Raw44B10LAEFSymmetry
open BB6Coverage BB6.Agent13BlankDelay

private def ef : StatePerm := swapStates 4 5

def parentE (w r : Bool) : PartialMachine :=
  FAR.fromCodes [7,24,11,0,13,16 + (if w then 2 else 0) + (if r then 1 else 0),14,6,24,24,24,24]

def parentF (w r : Bool) : PartialMachine :=
  FAR.fromCodes [7,24,11,0,13,20 + (if w then 2 else 0) + (if r then 1 else 0),14,6,24,24,24,24]

private theorem assigned (w r : Bool) (s : Slot) :
    (parentE w r s) = ((parentF w r (ef.backward s.1,s.2)).map (fun t => t.map (renameMove ef))) := by
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> cases w <;> cases r <;> decide +kernel

private theorem compat (w r : Bool) (m : Machine) (hm : compatible (parentF w r) m) :
    compatible (parentE w r) (renameTable ef m) := by
  intro s t ht
  rw [assigned w r s] at ht
  cases hp : parentF w r (ef.backward s.1,s.2) with
  | none => simp [hp] at ht
  | some u =>
    have he : u.map (renameMove ef) = t := by simpa [hp] using ht
    rw [← he]
    unfold renameTable
    rw [hm _ _ hp]

theorem transfer (B : Nat) (w r : Bool) (h : Cover (WeightedBound B) (parentE w r)) :
    Cover (WeightedBound B) (parentF w r) := by
  apply Cover.leaf _
  intro m hm
  apply weighted_rename_back B ef m (by decide +kernel) (firstOne_terminal (parentF w r) (by cases w <;> cases r <;> decide +kernel) m hm)
  exact h.sound _ (compat w r m hm)

theorem cover_0LF : Cover (WeightedBound 315) (parentF false false) := by
  apply transfer
  have h : parentE false false = BB6.Agent16Raw44B10LAC10LEClosed.parent := by rfl
  rw [h]
  exact BB6.Agent16Raw44B10LAC10LEClosed.cover

#print axioms transfer
#print axioms cover_0LF
end BB6.Agent16Raw44B10LAEFSymmetry
