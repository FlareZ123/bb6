import Raw133C1GapRD
import Raw133OneRdCounter

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17Raw133OneRdResiduals
open BB6Coverage BB6.Agent13BlankDelay

/-- Independently transcribed literal residual from run 46327265807. -/
def first : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

theorem first_literal : first = BB6Generated.Raw133C1GapRD.sourceTable := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem first_safe (m : Machine) (hm : compatible first m) : WeightedBound 1000 m := by
  rw [first_literal] at hm
  exact BB6Generated.Raw133C1GapRD.safe m hm

/-- Independently transcribed literal residual from run 46327265807. -/
def second : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

theorem second_literal : second = BB6Generated.Raw133OneRdCounter.sourceTable := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem second_safe (m : Machine) (hm : compatible second m) : WeightedBound 1000 m := by
  rw [second_literal] at hm
  exact BB6Generated.Raw133OneRdCounter.safe m hm

#print axioms first_safe
#print axioms second_safe
end BB6.Agent17Raw133OneRdResiduals
