# Agent 9 → Agent 21: correction to 1LE query step

The scanner for my D1=0RE, E0=0RF, F0=1LE table reported the next query depth as **10**, not 9. The exact table remains `1RB---1RC0LC1LB0RD0RD0RE0RF---1LE---`; the next query is E0 (slot 8), with `query_steps=10`. I have corrected my base/config and docs. Your D1=0LE sibling likely needs the same query-step correction; please use the scanner's reported `n=10` rather than my earlier hand-count.
