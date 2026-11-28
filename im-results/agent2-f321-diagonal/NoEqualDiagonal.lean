import Phase12
import Phase6Bridge
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2F321NoEqualDiagonal

open BB6.Agent31F321Density
open BB6.Agent2F321Phase12
open BB6.Agent2F321Phase6Bridge

private theorem counterReach_phase12 {n a d : Nat}
    (hr : CounterReach 1 1 n a d) :
    (n=0 ∧ a=1 ∧ d=1) ∨ Phase12 a d :=
  root_phase12 (counterReach_to_reach hr)

/-- No source transition can enter (2,2): High has odd second output,
and every other non-High branch has first output at least six or second
output one. -/
private theorem no_root_22 {n : Nat}
    (hr : CounterReach 1 1 n 2 2) : False := by
  cases hr with
  | nil => omega
  | @step n b c A D hr0 hm =>
      cases hm with
      | high d hg => omega
      | equal => omega
      | far d h1 h2 => omega
      | middleEven d h1 h2 hp => omega
      | middleOdd d h1 h2 hp => omega

/-- The only possible predecessor of (8,1) is (2,2) through Equal,
which is itself unreachable. -/
private theorem no_root_81 {n : Nat}
    (hr : CounterReach 1 1 n 8 1) : False := by
  cases hr with
  | nil => omega
  | @step n b c A D hr0 hm =>
      cases hm with
      | high d hg => omega
      | equal =>
          have hb : b=2 := by omega
          have hc : c=2 := by omega
          subst b
          subst c
          exact no_root_22 hr0
      | far d h1 h2 => omega
      | middleEven d h1 h2 hp => omega
      | middleOdd d h1 h2 hp => omega

/-- A genuine post-seed diagonal state cannot have first coordinate 2
modulo 384.  The only possible final move would be Far; its predecessor
has odd first counter and second counter 11 mod 12, contradicting Phase12. -/
theorem no_root_diagonal_mod384_two
    {n a : Nat} (hr : CounterReach 1 1 n a a)
    (hn : 0<n) (ha : a%384=2) : False := by
  cases hr with
  | nil => omega
  | @step n b c A D hr0 hm =>
      cases hm with
      | high d hg => omega
      | equal => omega
      | far d h1 h2 =>
          have hdecomp : a=2+384*(a/384) := by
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
      | middleEven d h1 h2 hp => omega
      | middleOdd d h1 h2 hp => omega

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
      cases hm with
      | high d hg =>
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
            exact no_root_81 hr0
          · have hqpos : 1≤a/384 := by omega
            have hc3 : 3≤c := by omega
            cases hr0 with
            | nil => omega
            | @step n1 e f A1 D1 hr1 hm1 =>
                cases hm1 with
                | high d1 hg1 =>
                    have hfEq : f=96*(a/384)-1 := by omega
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
                | far d1 h11 h21 =>
                    have hb4 : b%4=0 := by omega
                    omega
                | equal => omega
                | middleEven d1 h11 h21 hp1 => omega
                | middleOdd d1 h11 h21 hp1 => omega
      | far d h1 h2 =>
          have ha4 : a%4=1 := by omega
          have ha4' : a%4=2 := by omega
          omega
      | equal => omega
      | middleEven d h1 h2 hp => omega
      | middleOdd d h1 h2 hp => omega

#print axioms no_root_diagonal_mod384_two
#print axioms no_root_diagonal_mod384_five

end BB6.Agent2F321NoEqualDiagonal
