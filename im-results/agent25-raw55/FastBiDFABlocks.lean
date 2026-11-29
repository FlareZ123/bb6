import FastBiDFA
namespace BB6.Agent25FastBiDFABlocks
open BB6Coverage BB6.Agent32FastBiDFA

/-- Check 32 consecutive left-summary entries, including empty padding. -/
def blockCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) (k : Nat) : Bool :=
  (List.range 32).all fun j => (row c q a (32*k+j)).all (stateStepOK p c q a (32*k+j))

/-- Every original row entry is covered by its Euclidean quotient block. -/
theorem rowCheck_of_blocks {p c q a}
    (h : ∀ k, k < ((rows c q a).size+31)/32 → blockCheck p c q a k = true) :
    rowCheck p c q a = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hl' := List.mem_range.mp hl
  have hk : l/32 < ((rows c q a).size+31)/32 := by omega
  have h' := h (l/32) hk
  unfold blockCheck at h'
  have hj := List.all_eq_true.mp h' (l%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have heq : 32*(l/32)+l%32 = l := by omega
  simpa only [heq] using hj
#print axioms rowCheck_of_blocks
end BB6.Agent25FastBiDFABlocks
