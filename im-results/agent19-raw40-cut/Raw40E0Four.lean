import Raw40A0LEE00REExact
import Raw40A1LEE00REExact
import Raw40A1LEE00RBExact
import Raw40A1LEE00RCExact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0Four
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- Four canonical five-hole E0 children, each independently bounded. -/
def closed : List PartialMachine := [Raw40A0LEE00RE.p, Raw40A1LEE00RE.p,
  Raw40A1LEE00RB.p, Raw40A1LEE00RC.p]

theorem all_quotient : ∀ p ∈ closed, ∀ m, TNFQuotientCompatible p m → WeightedBound 5643 m := by
  intro p hp m hm
  simp only [closed, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · intro n d hn hd
    exact Nat.le_trans (Raw40A0LEE00RE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (Raw40A1LEE00RE.all_quotient m hm n d hn hd) (by decide)
  · intro n d hn hd
    exact Nat.le_trans (Raw40A1LEE00RB.all_quotient m hm n d hn hd) (by decide)
  · exact Raw40A1LEE00RC.all_quotient m hm

def equalTable (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun s => [false,true].all fun b => decide (p (s,b)=q (s,b))

theorem equalTable_sound (p q : PartialMachine) (h : equalTable p q = true) : p = q := by
  funext s
  rcases s with ⟨q',b⟩
  have hq := List.all_eq_true.mp h q' (List.mem_finRange q')
  have hb : b ∈ [false,true] := by cases b <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp hq b hb)

def prune (frontier : List (List Move × PartialMachine)) : List (List Move × PartialMachine) :=
  frontier.filter fun e => !(closed.any (equalTable e.2))

/-- The four exact audits splice into any canonical frontier without reopening
    already checked coverage. The ambient bound need only dominate 5643. -/
theorem prune_sound (B : Nat) (hB : 5643 ≤ B) (frontier : List (List Move × PartialMachine))
    (m : Machine) (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ prune frontier, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hh : closed.any (equalTable e.2) = true
    · obtain ⟨p,hp,heq⟩ := List.any_eq_true.mp hh
      have eq := equalTable_sound e.2 p heq
      left
      intro n d hn hd
      exact Nat.le_trans (all_quotient p hp m (eq ▸ hq) n d hn hd) hB
    · exact Or.inr ⟨e,by simp [prune,he,hh],hq⟩

#print axioms all_quotient
#print axioms prune_sound
end BB6.Agent19Raw40.E0Four
