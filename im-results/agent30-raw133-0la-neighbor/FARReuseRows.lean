import FARReuse

namespace BB6.Agent10FARReuse
open BB6Coverage BB6.Agent4Automata
open BB6.Agent1NGram (Trie bits)
set_option maxHeartbeats 0

def choicesRow (c : Cert) (ts : Choices) (q : Fin 6) (a : Bool) : Bool :=
  (ts.getD (2*q.val+a.toNat) []).all (rowChoiceOK c q a)

/-- Kernel evaluation can be separated by source row, without weakening
the checked invariant or introducing a computation axiom. -/
theorem choicesOK_of_rows (c : Cert) (ts : Choices)
    (hs : seedOK c = true)
    (hr : ∀ q a, choicesRow c ts q a = true) :
    choicesOK c ts = true := by
  unfold choicesOK
  rw [Bool.and_eq_true]
  refine ⟨hs, ?_⟩
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro a ha
  exact hr q a

#print axioms choicesOK_of_rows
end BB6.Agent10FARReuse
