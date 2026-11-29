import F126OddWide

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F126SmallGap
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass

/-- The old run-word simulator incorrectly rejected a singleton target in F1.
    The existing F1_turn theorem permits deleting the last one of a run. -/
theorem f_one_single (L R : List Bool) :
    run0 p 8 (frameF ([false,true]++L) R) =
      some ⟨0,one3++[false]++L,R⟩ := by
  exact F1_turn L R

/-- Short targets do not uniformly halt; the following are exact turns. -/
theorem a1_one (L R : List Bool) :
    run0 p 7 (frameA ([false,true,false]++L) R) =
      some ⟨0,[true,true]++L,[true,true,true,false]++R⟩ := by rfl

theorem a2_two (L R : List Bool) :
    run0 p 9 (frameA ([false,false,true,true,false]++L) R) =
      some ⟨0,[true,true]++L,[true,true,false,true,true,false]++R⟩ := by rfl

theorem f2_two (L R : List Bool) :
    run0 p 7 (frameF ([false,false,true,true,false]++L) R) =
      some ⟨0,[true,true]++L,[true,true,true,true,false]++R⟩ := by rfl

theorem f2_one_wide (L R : List Bool) :
    run0 p 6 (frameF ([false,false,true,false,false,false]++L) R) =
      some ⟨0,[true,true]++L,[true,true,false,true,true,true,false]++R⟩ := by rfl

/-- The A2 singleton with three following zeros resumes the left scan in F,
    rather than leaving an invalid singleton buffer. -/
theorem a2_one_wide (L R : List Bool) :
    run0 p 24 (frameA ([false,false,true,false,false,false]++L) R) =
      some (frameF L (one6++false::R)) := by rfl

/-- Genuine E0 gates. The final count includes the undefined query, not a
    fictitious executed transition. All tails are arbitrary. -/
theorem a1_two_halt (L R : List Bool) :
    run0 p 8 (frameA ([false,true,true,false]++L) R) = none := by rfl

theorem a2_three_halt (L R : List Bool) :
    run0 p 10 (frameA ([false,false,true,true,true,false]++L) R) = none := by rfl

theorem f2_three_halt (L R : List Bool) :
    run0 p 8 (frameF ([false,false,true,true,true,false]++L) R) = none := by rfl

theorem a3_one_halt (L R : List Bool) :
    run0 p 7 (frameA ([false,false,false,true,false]++L) R) = none := by rfl

theorem f3_one_halt (L R : List Bool) :
    run0 p 5 (frameF ([false,false,false,true,false]++L) R) = none := by rfl

theorem a2_one_two_one_halt (L R : List Bool) :
    run0 p 9 (frameA ([false,false,true,false,false,true,false]++L) R) = none := by rfl

theorem f2_one_two_one_halt (L R : List Bool) :
    run0 p 7 (frameF ([false,false,true,false,false,true,false]++L) R) = none := by rfl

theorem a2_one_one_three_halt (L R : List Bool) :
    run0 p 12 (frameA ([false,false,true,false,true,true,true,false]++L) R) = none := by rfl

theorem f2_one_one_three_halt (L R : List Bool) :
    run0 p 10 (frameF ([false,false,true,false,true,true,true,false]++L) R) = none := by rfl

/-- Exact suffix-parametric halting gate at an even section tip. -/
theorem even_tip_two_halt (k : Nat) (L : List Bool) :
    run0 p (17+8*k) (rightBlank (one4++rep pair k++[false,true,true,false]++L)) = none := by
  have h0 := start_even k ([false,true,true,false]++L)
  have h1 := a1_two_halt L (one3++rep pair k)
  have h : run0 p ((9+8*k)+8)
      (rightBlank (one4++rep pair k++([false,true,true,false]++L))) = none := by
    rw [run0_add,h0]
    exact h1
  simpa only [List.append_assoc,show 9+8*k+8=17+8*k by omega] using h

/-- A finite prepared counterexample to a naive large-interior-run invariant:
    all initial one-runs have length at least four, but this is not a
    blank-root-reachability statement. -/
def synthetic : List Bool :=
  ones 4++zeros 3++ones 7++zeros 1++ones 7++zeros 9++ones 4++
  zeros 5++ones 13++zeros 8++ones 7

theorem synthetic_halt : run0 p 5375 (rightBlank synthetic) = none := by decide

#print axioms f_one_single
#print axioms a1_one
#print axioms a2_two
#print axioms f2_two
#print axioms f2_one_wide
#print axioms a2_one_wide
#print axioms a1_two_halt
#print axioms a2_three_halt
#print axioms f2_three_halt
#print axioms a3_one_halt
#print axioms f3_one_halt
#print axioms a2_one_two_one_halt
#print axioms f2_one_two_one_halt
#print axioms a2_one_one_three_halt
#print axioms f2_one_one_three_halt
#print axioms even_tip_two_halt
#print axioms synthetic_halt
end BB6.Agent26F126SmallGap
