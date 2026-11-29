import Raw54PackedBridge
import Raw54PackedLastChecked
set_option autoImplicit false
namespace BB6.Agent8Raw54.Packed.Last
open BB6Coverage BB6.Agent13BlankDelay

def p : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨false,true,4⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,2⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,5⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨false,false,4⟩)
  | 4, false => some (some ⟨true,false,0⟩)
  | 4, true => some (some ⟨true,false,2⟩)
  | 5, true => some (some ⟨false,true,0⟩)
  | _, _ => none

theorem exact_table : encode p = table := by
  funext q a
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 := by omega
  rcases hq with h|h|h|h|h|h <;> cases a <;> simp [encode,p,table,h]

theorem covered (B : Nat) : Cover (WeightedBound B) p :=
  cover p cert (by rw [exact_table]; exact checked) B
#print axioms covered
end BB6.Agent8Raw54.Packed.Last
