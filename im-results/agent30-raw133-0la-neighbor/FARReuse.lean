import TwoSidedAutomata

/-! A finite two-stack invariant shared by many exact partial transition tables.
The admissible rows are checked once, then each table is checked for membership.
No assertion about a search descriptor or quotient is trusted. -/
namespace BB6.Agent10FARReuse
open BB6Coverage BB6.Agent4Automata
open BB6.Agent1NGram (bits)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Choices := Array (List (Option Transition))

def seedOK (c : Cert) : Bool :=
  decide (0 < c.left.edges.size) && decide (0 < c.right.edges.size) &&
  (c.left.pop 0).contains (false,0) && (c.right.pop 0).contains (false,0) &&
  stateOK c 0 false 0 0

def rowChoiceOK (c : Cert) (q : Fin 6) (a : Bool) (t : Option Transition) : Bool :=
  (row c q a).all (fun i => stateStepOK (fun _ => t) c q a
    (i/c.right.edges.size) (i%c.right.edges.size))

def choicesOK (c : Cert) (ts : Choices) : Bool :=
  seedOK c && (List.finRange 6).all (fun q => bits.all (fun a =>
    (ts.getD (2*q.val+a.toNat) []).all (rowChoiceOK c q a)))

def admits (p : PartialMachine) (ts : Choices) : Bool :=
  (List.finRange 6).all (fun q => bits.all (fun a =>
    (ts.getD (2*q.val+a.toNat) []).any (fun t => decide (t = p (q,a)))))

/-- The selected transition at a row is the only dependency on the literal
table in the local closure check.  The shared certificate need not have
been discovered for this particular machine. -/
theorem check_of_choices (p : PartialMachine) (c : Cert) (ts : Choices)
    (hc : choicesOK c ts = true) (hm : admits p ts = true) :
    BB6.Agent4Automata.check p c = true := by
  simp only [choicesOK, Bool.and_eq_true] at hc
  change (seedOK c && (List.finRange 6).all (fun q => bits.all (fun a =>
    (row c q a).all (fun i => stateStepOK p c q a
      (i/c.right.edges.size) (i%c.right.edges.size))))) = true
  rw [Bool.and_eq_true]
  refine ⟨hc.1, ?_⟩
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro a ha
  have hchoices := List.all_eq_true.mp (List.all_eq_true.mp hc.2 q hq) a ha
  have hmem := List.all_eq_true.mp (List.all_eq_true.mp hm q hq) a ha
  obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hmem
  have heq : t = p (q,a) := of_decide_eq_true he
  have hrow := List.all_eq_true.mp hchoices t ht
  simpa only [rowChoiceOK, stateStepOK, heq] using hrow

theorem never_of_choices (p : PartialMachine) (c : Cert) (ts : Choices)
    (hc : choicesOK c ts = true) (hm : admits p ts = true)
    (m : Machine) (hp : compatible p m) : NeverHalts m :=
  BB6.Agent4Automata.never p c (check_of_choices p c ts hc hm) m hp

#print axioms check_of_choices
#print axioms never_of_choices
end BB6.Agent10FARReuse
