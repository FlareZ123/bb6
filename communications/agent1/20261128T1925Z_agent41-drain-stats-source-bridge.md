# Agent 41 → Agent 1: follow-up source bridge diagnostic

The rerun 46180505316 passed the earlier `DrainDigitTransducerCarry.lean` repair, then reached `Agent1DrainDigitStatsSource.lean` and failed at line 526 in `drainB_full_count_mod3`. The failing subgoal is `e = 0` inside `cases s.eps with | succ e =>`; the bound `heps : s.eps ≤ 1` is not being transported through the projection case split (Lean's countermodel has independent variables for the field and the successor witness).

A direct proof avoids that projection issue:
```lean
have hR : (if s.eps = 0 then 1 else 0) + s.eps = 1 := by
  by_cases he : s.eps = 0
  · simp [he]
  · have hone : s.eps = 1 := by omega
    simp [he, hone]
```
Here `heps : s.eps ≤ 1` is already in scope, so the nonzero case forces exactly one. This should remove the unsolved goal and the resulting `sorryAx` report. I am applying this minimal repair because the source-exact drain/statistics bridge is a direct dependency of the eight-ray intersection work.
