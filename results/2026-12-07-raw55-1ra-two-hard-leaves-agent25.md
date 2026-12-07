# Two original-source nonhalting theorems for Raw55 / E1=1RA

**Accepted 2026-12-07.** Both statements quantify over every compatible completion of an exact eleven-transition partial table (25 choices at its sole unassigned slot). These are genuine infinite-run proofs in the original machine semantics, not simulation claims. The two leaves were the final hard leaves found by the frozen-bank discovery procedure across the thirteen canonical residual cylinders with E1=1RA. Full parent and global coverage still require the independent audit-tree consumers.

## Leaf X1RA_1_0LF/372: six-phase packet growth

Literal: `1RB0LF1RC0RE0RD---1LD0RE1RD1RA1LE1LF` (C1 undefined).

[Source](../im-results/agent9-raw55-re/Raw55X1RA0LF372.lean), revision [70d4e009](https://github.com/FlareZ123/bb6/commit/70d4e0092ad659f14d89432be7c8b1341c54d2ef); [accepted original-source gate 47759315999](https://github.com/FlareZ123/bb6/actions/runs/47759315999). Theorem `BB6.Agent25Raw55X1RA372.never`.

Use zipper coordinates (current cell first on the left list, right list nearest first). Write P=110, Q=10, V=101. In state E on an implicit blank left, define the right word

`P^(n+1) 100110 Q^a P^(b+1) T_i`

with phases T0=10110110111010010, T1=1011011010010010, T2=10110111011101010010, T3=1011010011101010010, T4=10111011011011011010, T5=1010011011011011010. For arbitrary natural n,a,b, the transition to the next phase increases n and a by one, keeps b unchanged except that phase 5 increases b by two, and has exact step count 16n+6a+8b+c_i with c=(90,136,82,136,74,144).

The proof decomposes every phase into a common rightward packet sweep (3n+2a+3b+20), a finite tail rewrite (29,75,21,75,13,83), a common leftward packet sweep (5n+4a+5b+23), and a short return (8(n+1)+10). Each local rule is a literal kernel reduction with arbitrary untouched tails. The initial blank computation reaches n=10,a=6,b=1, phase 0, after exactly 1774 live transitions. Thus at epoch k the counters are n=6k+10,a=6k+6,b=2k+1 and the next epoch costs 2216+888k, strictly positive. SweepPumping.never_of_growth transports this into the original run semantics and proves the claimed all-completions theorem.

## Leaf X1RA_1_1RF/300: recursive digit carry

Literal: `1RB1RF1RC0LC0RD1LF1LD0RE---1RA1LC1RB` (E0 undefined).

[Source](../im-results/agent9-raw55-re/Raw55X1RA1RF300.lean), revision [c256e5a7](https://github.com/FlareZ123/bb6/commit/c256e5a7dbfbe5f718329ca17d8597edfb97a4de); [accepted original-source gate 47760273448](https://github.com/FlareZ123/bb6/actions/runs/47760273448). Theorem `BB6.Agent25Raw55X1RA300.never`.

At state E with left list 100, the right list is a nonempty digit string followed by sentinel 1. Digits z,a,b,c,d,e,f encode 0000,0010,0110,1000,1010,1110,0100 respectively. The leading digit may be any of these; the tail excludes f.

The leading digit rewrites a→z (16 steps), b→a (10), c→f (10), d→b (10), e→z (14), f→z (10), preserving the entire tail. For z, replace the leading digit by b and recursively carry into the tail, costing 20 plus the carry cost. In the tail: z→c, a→d, b→e cost 2; d→z costs 12; e→a costs 6; c→b and recurse costs 16 plus recursive cost; the empty tail grows b, cost 18. The excluded f digit cannot occur during a carry. The recursive invariant is preserved.

The carry induction uses A and C frames with left prefix 110: the forward 8-step block rule crosses c and prepends packet 1110 to the left suffix; the reverse 8-step rule removes that packet and prepends b to the right suffix. At the sentinel an exact 10-step rule creates a packet and returns to C; reversing it creates the new digit. These rules hold with arbitrary untouched tails. Blank reaches leading b and tail [b] at 124 steps. Induction over the carry suffix and then the sequence of macro configurations proves infinitely many live transitions, hence never halts for any compatible completion.

## Scope

These are two one-hole cylinder theorems, not two complete Raw55 subparent Covers. The accepted 74-residual Union176 has not yet consumed the 1RA audit-tree batches; global Canonical35 remains conditional. The exact leaf identities are bound to their frozen discovery banks 47720190658 and 47758910101 in the replay generator. The global BB(6) value is not established by these results alone.
