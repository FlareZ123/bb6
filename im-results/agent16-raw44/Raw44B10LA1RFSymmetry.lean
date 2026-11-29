import Raw44B10LAC11REClosedAssembled
import WeightedTNF

namespace BB6.Agent16Raw44B10LA1RFSymmetry
open BB6Coverage BB6.Agent13BlankDelay

private def ef : StatePerm := swapStates 4 5

def parentF : PartialMachine :=
  FAR.fromCodes [7,24,11,0,13,23,14,6,24,24,24,24]

private theorem assigned (s : Slot) :
    BB6.Agent16Raw44B10LAC11REClosed.parent s =
      ((parentF (ef.backward s.1,s.2)).map (fun t => t.map (renameMove ef))) := by
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

private theorem compat (m : Machine) (hm : compatible parentF m) :
    compatible BB6.Agent16Raw44B10LAC11REClosed.parent (renameTable ef m) := by
  intro s t ht
  rw [assigned s] at ht
  cases hp : parentF (ef.backward s.1,s.2) with
  | none => simp [hp] at ht
  | some u =>
    have he : u.map (renameMove ef) = t := by simpa [hp] using ht
    rw [← he]
    unfold renameTable
    rw [hm _ _ hp]

theorem cover_1RF : Cover (WeightedBound 2082) parentF := by
  apply Cover.leaf _
  intro m hm
  apply weighted_rename_back 2082 ef m (by decide +kernel) (firstOne_terminal parentF (by decide +kernel) m hm)
  exact BB6.Agent16Raw44B10LAC11REClosed.cover.sound _ (compat m hm)

#print axioms cover_1RF
end BB6.Agent16Raw44B10LA1RFSymmetry
