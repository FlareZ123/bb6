import NGramCertificate

namespace BB6.Agent9Raw55NGramRows
open BB6Coverage BB6.Agent1NGram

def rowCheck (p : PartialMachine) (c : Cert) (q : Fin 6) (a : Bool) : Bool :=
  (row c q a).all (fun i => stateStepOK p c q a (i/2^(c.n+1)) (i%2^(c.n+1)))

theorem check_of_rows (p : PartialMachine) (c : Cert)
    (hl : edgeOK c.left 0 false = true)
    (hr : edgeOK c.right 0 false = true)
    (hs : stateOK c 0 false 0 0 = true)
    (hc : ∀ q a, rowCheck p c q a = true) :
    check p c = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨hl, hr⟩, hs⟩, fun q _ a _ => hc q a⟩

#print axioms check_of_rows
end BB6.Agent9Raw55NGramRows
