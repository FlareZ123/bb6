# Raw55 LF1LB leaf 156: exact two-stack run-list reduction

**Status:** exact paper-level macro reduction, with a protected-tail checker and a reproducible finite diagnostic. No nonhalting certificate, source-accepted Cover, or global hypothesis removal is claimed.

Exact partial table: `1RB0RF_1RC0LB_0RD1RA_1LD0RE_---1LF_1LB1RA` (E0 is the sole hole). This is the last mathematically undecided open ID in the LF1LB discovery partition; ID 2266 has a separate paper proof and Lean candidate. The reduction below avoids simulating the transient A/B/C/D/E/F control states and singles out the only unsafe macro.

## Physical interpretation

At an A macro, write A(L,R) with L nearest-first strict-left, R nearest-first scanned-inclusive right. At a B macro, write B(L,R), where L is nearest-first **scanned-inclusive left**, and the physical strict-right tape is 111R. Words have infinite implicit zero tails. A macro is a positive number of defined transitions, not an arbitrary abstract step.

For arbitrary protected tails X,Y, the following are exact local identities. The listed trace is a sequence of state/read pairs, not a heuristic observation.

| Input | Output | Defined transitions | Trace |
|---|---|---:|---|
| A(X,11Y) | A(10X,Y) | 2 | A1 F1 |
| A(X,10Y) | A(11X,Y) | 4 | A1 F0 B0 C1 |
| A(X,001Y) | A(111X,Y) | 3 | A0 B0 C1 |
| A(X,00011Y) | A(1111X,1Y) | 8 | A0 B0 C0 D1 E1 F0 B0 C1 |
| A(X,0000Y) | B(1X,Y) | 8 | A0 B0 C0 D0 D0 D1 E1 F0 |
| A(1^k0X,01Y) | B(X,0^kY) | k+10 | A0 (B1)^(k+2) B0 C0 D0 D0 D1 E1 F0 |
| B(0X,Y) | A(1011X,Y) | 4 | B0 C1 A1 F1 |
| B(10X,Y) | A(10111X,Y) | 10 | B1 B0 C0 D1 E1 F0 B0 C1 A1 F1 |
| B(1^r0X,Y), r≥2 | B(X,0^(r−2)111Y) | r+7 | (B1)^r B0 C0 D0 D0 D1 E1 F0 |
| A(X,00010Y) | E0 query | 4 before query | A0 B0 C0 D1 |

The fixed identities follow directly from the displayed transitions. For the two variable-length identities, B1 erases one scanned 1 and moves one cell left without changing state. Induct on the number of such erasures. For A01 the first two erased ones are the original 1 and the 1 written by A0; k further ones are the explicit left run. For B(1^r0X,Y) all r erasures are in the scanned-inclusive left word. In both cases the remaining seven-transition suffix is B0 C0 D0 D0 D1 E1 F0, which writes three ones in the strict-right prefix of the new B state and leaves the next left cell unqueried. In the B case r≥2 guarantees the D0,D0 reads; in A01 the two additional B1 erasures guarantee them. This proves the parameter ranges for all k≥0 and r≥2, including the endpoints. All reads and writes are in the specified finite prefixes, and the final scan is allowed to be at the first untouched cell. The checker uses precisely this convention.

The A cases partition all infinite right words with finite nonblank support. The B cases partition all finite left words followed by blanks. Thus the macro system is complete until the first E0 query; every other macro has positive finite cost.

## Exact run-list encoding

After trimming outer zero tails, the left word at macro boundaries is either empty or a sequence of positive one-runs separated by exactly one zero. Encode it by a stack of positive integers, nearest first. The right word is encoded by a stack of pairs (g,m), each meaning 0^g1^m; m≥1, g≥0 for the first pair and g≥1 for every subsequent pair. Empty right stack means all zeros.

The initial A configuration has both stacks empty. Let inc(d) add d to the top left run, creating a run of d if empty. Let gap(d) add d to the first right gap if nonempty, and leave the empty stack unchanged.

| Phase/input | Left operation | Right operation | Next |
|---|---|---|---|
| A, (0,m≥2) | push 1 | replace by (0,m−2), omit if zero | A |
| A, (0,1) | inc(2) | pop; gap(−1) | A |
| A, (1,m) | pop k, using k=0 if empty | pop; prepend (k,m−1) if m>1, otherwise gap(k) | B |
| A, (2,m) | inc(3) | pop; prepend (0,m−1) if m>1 | A |
| A, (3,m≥2) | inc(4) | pop; prepend (0,m−1) | A |
| A, (3,1) | — | — | E0 query |
| A, (g≥4,m) | inc(1) | replace by (g−4,m) | B |
| A, empty right | inc(1) | unchanged | B |
| B, empty left | set [1,2] | unchanged | A |
| B, top left 1 | pop; inc(3); push 1 | unchanged | A |
| B, top left r≥2 | pop | prepend (r−2,3), merging with first (0,m) into (r−2,m+3) if present | B |

These formulas follow by concatenation of the exact word caps above. They preserve the left single-zero separators and canonical right run partition, so induction establishes the encoding on the entire macro orbit, not merely on sampled tape shapes. In particular, after any noninitial A macro boundary the left stack has at least two runs and its top is not 2. (The only potential exception is an A increment from empty; initial A instead enters B, and neither an A→A macro nor a B→A macro can remove a left run without restoring this property.)

**Exact decision equivalence.** All fillings of E0 are nonhalting if and only if the deterministic run-list orbit from the two empty stacks never reaches A with first right pair (3,1). The forward implication uses the explicit halting filling of E0 if a query occurs; the reverse implication uses the positive defined macro lengths and determinism. A finite orbit scan does not prove that the unsafe case is absent forever.

## Reproduction and open proof obligation

`node raw55_lf1lb_156_macro.js 10000000` checks the fixed protected-tail identities and sampled variable caps up to 255, then runs the exact encoded dynamics. In the V8 tool runtime all cap assertions passed; 10,000,000 macros comprised 65,537,609 defined primitive transitions and 5,807 B-bottom returns. Maximum observed left run, right gap and right one-run were respectively 13, 11, 15. Those are observations, **not global bounds**.

The accompanying `raw55_lf1lb_156_runabs.js` tries finite two-stack run-list abstractions. Shallow choices reach spurious unsafe states or exceed an artificial length bound; deeper choices exceed the search budget. None constitutes a certificate. A useful next step is a closed relational grammar for the right words and head context or an exact transducer for the B-bottom section returns. These must actually exclude A(3,1), and any bound on run values must itself be proved inductive. The source-level Lean adapter and LF1LB partition join are still outstanding.
