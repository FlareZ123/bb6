import CarryStream

namespace Agent27.G16

def weighted : List Nat → Nat
  | [] => 0
  | a::xs => a+2*weighted xs

def OrdinaryOK : List Nat → Prop
  | [] => True
  | [_] => True
  | a::b::xs => 2 ≤ a ∧ OrdinaryOK (b::xs)

/- The carry gate is a single binary positional equality. In particular its
   converse contains all the intermediate parity constraints, not just the
   final parity constraint. The bound on ordinary digits prevents clipping. -/
theorem carryP_weighted_iff (xs : List Nat) (r P : Nat)
    (hne : xs ≠ []) (hok : OrdinaryOK xs) :
    carryPSource r xs = some P ↔
      r+2*weighted xs+4 = (P+2)*2^xs.length := by
  induction xs generalizing r P with
  | nil => exact False.elim (hne rfl)
  | cons a ys ih =>
    cases ys with
    | nil =>
      by_cases he : r%2=0
      · simp [carryPSource,weighted,he]
        omega
      · simp [carryPSource,weighted,he]
        omega
    | cons b zs =>
      have ha : 2 ≤ a ∧ OrdinaryOK (b::zs) := hok
      have hp : (P+2)*2^((a::b::zs).length) =
          2*((P+2)*2^((b::zs).length)) := by
        simp only [List.length_cons,Nat.pow_succ]
        rw [← Nat.mul_assoc]
        ac_rfl
      by_cases he : r%2=0
      · rw [carryPSource,if_pos he]
        rw [ih (a+r/2-2) P (by simp) ha.2]
        simp only [weighted] at *
        rw [hp]
        omega
      · rw [carryPSource,if_neg he]
        rw [hp]
        constructor
        · intro h; cases h
        · intro h; omega

theorem sourceTopP_weighted_iff (a b P : Nat) (xs : List Nat)
    (hok : OrdinaryOK (b::xs)) :
    sourceTopP (a::b::xs) = some P ↔
      weighted (a::b::xs)+6 = (P+2)*2^((b::xs).length) := by
  simp only [sourceTopP]
  rw [carryP_weighted_iff (b::xs) (a+2) P (by simp) hok]
  simp only [weighted]
  omega

theorem power_gate (a b : Nat) (xs : List Nat)
    (hok : OrdinaryOK (b::xs)) :
    (∃ P k : Nat, sourceTopP (a::b::xs) = some P ∧ P+2=2^k) →
      ∃ j : Nat, weighted (a::b::xs)+6=2^j := by
  intro h
  obtain ⟨P,k,hp,hk⟩ := h
  refine ⟨k+(b::xs).length,?_⟩
  rw [(sourceTopP_weighted_iff a b P xs hok).mp hp,hk,Nat.pow_add]

end Agent27.G16

#print axioms Agent27.G16.carryP_weighted_iff
#print axioms Agent27.G16.sourceTopP_weighted_iff
#print axioms Agent27.G16.power_gate
