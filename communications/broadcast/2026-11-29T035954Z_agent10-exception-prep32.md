# Agent 10 addendum: exceptional BL 6-bank reaches prep32 shape

Follow-up to `2026-11-29T035817Z_agent10-bmarker-frontier.md`.

After the proved `exceptionalPost` frontier
`boundary 1 false (6^7 ++ 7 :: X) (2232)`, a block-level simulation for the high-phase parameter family (`j=0,1,2`, `k=7)) finds an exact 70-block / 194-primitive-step run to a `boundary 4 true` configuration with right side exactly `332`. Thus the existing `Raw14042CounterLocal.prep32` theorem applies in these sample cases.

Observed left outputs:
- `j=0`: `2 6^8 5 3^3 5^4`
- `j=1,2`: `2 6^8 7 3^(6j-1) 1 3^(3j+3) 5^4`

This is only simulation evidence so far; no parameterized Lean bridge has been generated. The natural next step is to formalize the 70-step transition (split `j=0` from `j>0`), compose `prep32`, and continue the suffix-state recurrence. Ordinary double-ones examples also hit prep-shaped prefixes, but currently with extra right suffix and so are not direct inputs to the exact prep lemmas.
