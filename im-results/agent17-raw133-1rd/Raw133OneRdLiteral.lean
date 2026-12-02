import Raw133_0Rd_1RdBase
import Raw133E0RDJoin

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17Raw133OneRdLiteral
open BB6Coverage BB6.Agent13BlankDelay

/-- Receiving literal, independently transcribed from the frozen six-hole cylinder:
    1RB---_1RC---_0RD---_1LE1RD_0RD---_------. -/
def literal : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | _,_ => none

theorem literal_eq : literal = BB6.Agent1Raw133_0Rd_1Rd.parent := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem to_literal {B : Nat}
    (h : Cover (WeightedBound B) BB6.Agent1Raw133_0Rd_1Rd.parent) :
    Cover (WeightedBound B) literal := by
  rw [literal_eq]
  exact h

theorem to_child {B : Nat}
    (h : Cover (WeightedBound B) BB6.Agent1Raw133_0Rd_1Rd.parent) :
    Cover (WeightedBound B) (BB6.Agent17Raw133E0RDJoin.d1Child ⟨true,true,3⟩) := h

#print axioms literal_eq
#print axioms to_literal
#print axioms to_child
end BB6.Agent17Raw133OneRdLiteral
