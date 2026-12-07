import F224RunCertificate

namespace BB6.Agent40F224Runs

instance acceptDecidable (d : DFA k) (w : List Nat) : Decidable (d.accept w) := by
  unfold DFA.accept
  infer_instance

instance boundedDecidable (M : Nat) (w : List Nat) : Decidable (Bounded M w) :=
  match w with
  | [] => isTrue (bounded_nil M)
  | a::w =>
    letI := boundedDecidable M w
    decidable_of_iff (a ≤ M ∧ Bounded M w) (bounded_cons M a w).symm

instance summarizedDecidable (d : DFA k) (c : Certificate k) (M : Nat)
    (q : Fin k) (pref : List Nat) (t : Fin k) :
    Decidable (summarized d c M q pref t) := by
  cases pref <;> unfold summarized <;> infer_instance

end BB6.Agent40F224Runs
