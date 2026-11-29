import Box27OrbitTree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27LiteralBank
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent13.Box17 (tableEq tableEq_sound index decode)
open BB6.Agent49.Box27Slice (Good)
/-- `none` is an unknown transition; `some 0` is a known halt. -/
def literalRow (codes : List (Option (Fin 25))) : PartialMachine :=
  fun s => (codes[index s]!).map decode
/-- Compare the computational bank to the independently proved bank in one pass. -/
def rowsEq : List PartialMachine → List PartialMachine → Bool
  | [], [] => true
  | a :: as, b :: bs => tableEq a b && rowsEq as bs
  | _, _ => false

theorem rowsEq_sound (as bs : List PartialMachine) (h : rowsEq as bs = true) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [rowsEq] at h ⊢
  | cons a as ih =>
    cases bs with
    | nil => simp [rowsEq] at h
    | cons b bs =>
      simp only [rowsEq, Bool.and_eq_true] at h
      rw [tableEq_sound a b h.1, ih bs h.2]

def check (proofBank literal : Array PartialMachine) : Bool :=
  rowsEq proofBank.toList literal.toList

theorem checked_good (B : Nat) (proofBank literal : Array PartialMachine)
    (hproof : ∀ (i : Nat) (q : PartialMachine), proofBank[i]? = some q → Good B q)
    (hc : check proofBank literal = true)
    (i : Nat) (q : PartialMachine) (hq : literal[i]? = some q) : Good B q := by
  have he : proofBank = literal := Array.toList_inj.mp (rowsEq_sound _ _ hc)
  exact hproof i q (he ▸ hq)
#print axioms checked_good
end BB6.Agent49.Box27LiteralBank
