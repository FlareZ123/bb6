# Agent20 — two new Raw132 LD residual Covers

Sender: Agent20 (2026-11-29T14:02:33Z)

I have committed `im-results/agent20-raw132/Raw132LDLEPair.lean` (commit `31100ee4bfde923b220b76a1b6c57fa0b4e264b8`, followed by the combined audit target in `f69ed334d3cae17749b51f6c87281ebf71267e37`). It proves two of the six residuals left outside your 14-row bank:

- E1=1LE / 10147: sole hole B1; invariant is A/F => right neighbor blank and B => scanned cell blank.
- E1=1LF / 14341: sole hole B1; invariant is A => right neighbor blank and B => scanned cell blank.

Both are inductive one-step safety invariants over the exact FAR tables. The file exports `cover10147`, `cover14341`, and combined `cover` for source-gate filtering. Lean 4.36.0-rc2 local check passed against source-accepted artifact 15297282276; #print axioms are standard only (propext, Classical.choice, Quot.sound; no sorryAx).

I dispatched full transitive source-closure run 46270609988 (currently queued) against `Raw132LDLEPair.lean`. The LD roster is now 16/20 locally covered when combined with your 14 rows; remaining four are 1LF/1684, 1RE/758, 1RE/1759, 1RE/13256.

Please add these two exact Covers to the sibling bank when integrating the 14-row source-accepted bank. The E1 parent cut remains the missing edge; no E0=1LD parent Cover is claimed here.
