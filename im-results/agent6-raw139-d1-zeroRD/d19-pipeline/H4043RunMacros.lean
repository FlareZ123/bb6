import H4043RightSweep

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H4043
open BB6Coverage BB6Coverage.Agent31Pump

/-- F erases an arbitrary leading run of ones. The explicit zero
is its stopping cell, not a consumed cell. -/
theorem f_erase (n : Nat) (L R : List Bool) :
    run0 p n (cfg 5 (List.replicate n true ++ false::L) R) =
      some (cfg 5 (false::L) (List.replicate n false ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 p 1
        (cfg 5 (true::(List.replicate n true ++ false::L)) R) =
        some (cfg 5 (List.replicate n true ++ false::L) (false::R)) := rfl
    have H := join0 h (ih (false::R))
    simpa only [List.replicate_succ,List.cons_append,zeros_push,Nat.add_comm n 1] using H

/-- A1 removes a whole left one-run of length n+1, the following
zero, and one more cell. E0 returns A; E1 restarts D. -/
theorem a_run (n : Nat) (b : Bool) (L R : List Bool) :
    run0 p (n+3)
      (cfg 0 (true::(List.replicate n true ++ false::b::L)) R) =
      some (cfg (if b then 3 else 0) L
        (true::(List.replicate (n+1) false ++ true::R))) := by
  have h0 : run0 p 1 (cfg 0 (true::(List.replicate n true ++ false::b::L)) R) =
    some (cfg 5 (List.replicate n true ++ false::b::L) (true::R)) := rfl
  have h1 := join0 h0 (f_erase n (b::L) (true::R))
  have h2 : run0 p 2 (cfg 5 (false::b::L) (List.replicate n false ++ true::R)) =
    some (cfg (if b then 3 else 0) L
      (true::false::(List.replicate n false ++ true::R))) := by cases b <;> rfl
  have H := join0 h1 h2
  simpa only [List.replicate_succ,List.cons_append,
    show 1+n+2=n+3 by omega] using H

/-- A run of length at least three, with the three zero separator,
returns safely to C0. This is the general long-run branch of the
leftward turnaround; no right-tail assumption is necessary. -/
theorem a_finish_safe (k : Nat) (L R : List Bool) :
    run0 p (k+9)
      (cfg 0 (true::true::true::(List.replicate k true ++ false::false::false::L)) R) =
      some (cfg 2 (false::true::true::true::true::L)
        (List.replicate k false ++ true::R)) := by
  have h := a_run (k+2) false (false::L) R
  change run0 p (k+2+3)
      (cfg 0 (true::true::true::(List.replicate k true ++ false::false::false::L)) R) =
    some (cfg 0 (false::L)
      (true::false::false::false::(List.replicate k false ++ true::R))) at h
  have g : run0 p 4 (cfg 0 (false::L)
      (true::false::false::false::(List.replicate k false ++ true::R))) =
    some (cfg 2 (false::true::true::true::true::L)
      (List.replicate k false ++ true::R)) := rfl
  simpa only [show k+2+3+4=k+9 by omega] using join0 h g

/-- The exact hazardous run: two ones followed by three zeros.
The next C query is C1, independently of both untouched tails. -/
theorem a_finish_bad (L R : List Bool) :
    run0 p 8 (cfg 0 (true::true::false::false::false::L) R) =
      some (cfg 2 (true::true::true::true::true::L) R) := rfl

/-- A singleton run followed by three zeros is not hazardous if
the right stack starts in 1. Two AB pairs transport control to that
one and create an A1 run of at least five ones. -/
theorem a_bounce_single (L R : List Bool) :
    run0 p 7 (cfg 0 (true::false::false::false::L) (true::R)) =
      some (cfg 0 (true::true::true::true::true::L) R) := rfl

/-- Every D entry created by E1 or C0 has a right-hand 1.
For an arbitrary token w and its first 00 delimiter, this macro
ends at A1 with at least two zeros immediately to its left and a
one immediately to its right. -/
theorem d_restart {w : List Bool} (hw : Token w) (b : Bool) (L R : List Bool) :
    run0 p ((if b then 1 else 3) + scanCost w + 3)
      (cfg 3 (b::L) (true::(w++false::false::R))) =
      some (cfg 0
        (true::false::(List.replicate w.length false ++ false::L)) (true::R)) := by
  have h : run0 p (if b then 1 else 3)
      (cfg 3 (b::L) (true::(w++false::false::R))) =
      some (cfg 3 (true::false::L) (w++false::false::R)) := by cases b <;> rfl
  have h1 := join0 h (scan_token hw (false::L) (false::false::R))
  have h2 : run0 p 3
      (cfg 3 (true::(List.replicate w.length false ++ false::L)) (false::false::R)) =
      some (cfg 0 (true::false::(List.replicate w.length false ++ false::L)) (true::R)) := rfl
  exact join0 h1 h2

/-- Second common left cap, uniform in all remaining stock and right
context. -/
theorem left46 (L R : List Bool) :
    run0 p 46
      (cfg 2 (false::true::true::true::true::false::false::false::false::false::false::L)
        (true::true::false::false::R)) =
      some (cfg 2 (false::true::true::true::true::L)
        (false::false::true::false::true::true::false::false::false::true::R)) := rfl

#print axioms f_erase
#print axioms a_run
#print axioms a_finish_safe
#print axioms a_finish_bad
#print axioms a_bounce_single
#print axioms d_restart
#print axioms left46
end BB6.Agent6H4043
