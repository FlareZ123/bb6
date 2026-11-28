import Phase12
import Phase6Bridge
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent31F321Density

/-- Expose the five possible output shapes of one source-counter move
without dependent elimination on the arithmetic output indices. -/
theorem CounterMove.outcomes {a d A D : Nat} (h : CounterMove a d A D) :
    (A=a-d-2 ∧ D=2*d+3) ∨
    (A=2*a+4 ∧ d=a ∧ D=1) ∨
    (A=4*a+6 ∧ D=d-3*a) ∨
    (A=4*a+6 ∧ D=2) ∨
    (A=4*a+6 ∧ D=1) := by
  cases h with
  | high d hg => exact Or.inl ⟨rfl,rfl⟩
  | equal => exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  | far d h1 h2 => exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  | middleEven d h1 h2 hp =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  | middleOdd d h1 h2 hp =>
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))

end BB6.Agent31F321Density

namespace BB6.Agent2F321NoEqualDiagonal

open BB6.Agent31F321Density
open BB6.Agent2F321Phase12
open BB6.Agent2F321Phase6Bridge

private theorem counterReach_phase12 {n a d : Nat}
    (hr : CounterReach 1 1 n a d) :
    (n=0 ∧ a=1 ∧ d=1) ∨ Phase12 a d :=
  root_phase12 (counterReach_to_reach hr)

private theorem no_root_22 {n : Nat}
    (hr : CounterReach 1 1 n 2 2) : False := by
  cases hr with
  | @step n b c A D hr0 hm =>
      rcases CounterMove.outcomes hm with hhigh | hequal | hfar | hme | hmo
      · omega
      · omega
      · omega
      · omega
      · omega

private theorem no_root_81 {n : Nat}
    (hr : CounterReach 1 1 n 8 1) : False := by
  cases hr with
  | @step n b c A D hr0 hm =>
      rcases CounterMove.outcomes hm with hhigh | hequal | hfar | hme | hmo
      · omega
      · have hb : b=2 := by omega
        have hc : c=2 := by omega
        subst b
        subst c
        exact no_root_22 hr0
      · omega
      · omega
      · omega

/-- A genuine post-seed diagonal state cannot have first coordinate 2
modulo 384.  The only possible final move would be Far; its predecessor
has odd first counter and second counter 11 mod 12, contradicting Phase12. -/
theorem no_root_diagonal_mod384_two
    {n a : Nat} (hr : CounterReach 1 1 n a a)
    (hn : 0<n) (ha : a%384=2) : False := by
  cases hr with
  | nil => omega
  | @step n b c A D hr0 hm =>
      rcases CounterMove.outcomes hm with hhigh | hequal | hfar | hme | hmo
      · omega
      · omega
      · have hdecomp : a=2+384*(a/384) := by
          have h := Nat.mod_add_div a 384
          rw [ha] at h
          omega
        have hb4 : b%4=3 := by omega
        have hc12 : c%12=11 := by omega
        have hphase := counterReach_phase12 hr0
        rcases hphase with hseed | hp
        · rcases hseed with ⟨hn0,hb,hc⟩
          subst b
          subst c
          omega
        · unfold Phase12 at hp
          rcases hp with hodd | h40 | h42
          · omega
          · omega
          · omega
      · omega
      · omega

/-- A genuine post-seed diagonal state cannot have first coordinate 5
modulo 384.  A final High move has predecessor (8+576q,1+192q).
For q>0 that state itself can only have a High predecessor, violating
Phase12; for q=0 it is (8,1), whose only predecessor would be (2,2). -/
theorem no_root_diagonal_mod384_five
    {n a : Nat} (hr : CounterReach 1 1 n a a)
    (hn : 0<n) (ha : a%384=5) : False := by
  cases hr with
  | nil => omega
  | @step n0 b c A D hr0 hm =>
      rcases CounterMove.outcomes hm with hhigh | hequal | hfar | hme | hmo
      · rcases hhigh with ⟨hA,hD⟩
        have hdecomp : a=5+384*(a/384) := by
          have h := Nat.mod_add_div a 384
          rw [ha] at h
          omega
        have hcEq : c=1+192*(a/384) := by omega
        have hbEq : b=8+576*(a/384) := by omega
        by_cases ha5 : a=5
        · have hc1 : c=1 := by omega
          have hb8 : b=8 := by omega
          subst b
          subst c
          exact no_root_81 (by simpa [ha5] using hr0)
        · have hqpos : 1≤a/384 := by omega
          have hc3 : 3≤c := by omega
          cases hr0 with
          | nil => omega
          | @step n1 e f A1 D1 hr1 hm1 =>
              rcases CounterMove.outcomes hm1 with hhigh1 | hequal1 | hfar1 | hme1 | hmo1
              · have hfEq : f=96*(a/384)-1 := by omega
                have heEq : e=9+672*(a/384) := by omega
                have hf12 : f%12=11 := by omega
                have heOdd : e%2=1 := by omega
                have hphase := counterReach_phase12 hr1
                rcases hphase with hseed | hp
                · rcases hseed with ⟨hn1,he,hf⟩
                  subst e
                  subst f
                  omega
                · unfold Phase12 at hp
                  rcases hp with hodd | h40 | h42
                  · omega
                  · omega
                  · omega
              · omega
              · have hb4 : b%4=0 := by omega
                omega
              · omega
              · omega
      · omega
      · have ha4 : a%4=1 := by omega
        have ha4' : a%4=2 := by omega
        omega
      · omega
      · omega

#print axioms no_root_diagonal_mod384_two
#print axioms no_root_diagonal_mod384_five

end BB6.Agent2F321NoEqualDiagonal
