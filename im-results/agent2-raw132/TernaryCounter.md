# Raw132 LC: a shared exact ternary odometer for 2485 and 2552

**Mathematical result (paper proof against literal original transitions, not yet Lean accepted):** both of the following one-hole cylinders are nonhalting for every completion. They have an explicit unbounded ternary odometer, with exact primitive-time growth. These are internal Raw132 E0=1LC/D1=0LE audit residuals, not additional community holdout decisions.

| ID | Literal |
|---|---|
| 2485 | `1RB1RC_1RC1RA_0RD0LF_0RE0LE_1LC---_0RA1LF` |
| 2552 | `1RB1RC_1RC1RA_0RD0LF_0RE0LE_1LC---_0RB1LF` |

The only difference is F0; E1 is the sole hole in both. The earlier paired-digit proof for 2551/7170 cannot be reused verbatim because their A1 moves left. Here A1 moves right, and the correct unbounded invariant uses **two paired digits per ternary digit**, rather than a local forbidden-subword test.

## Exact return rules

For 2485 use the A-state hub at physical cell 0, with all cells left of the hub blank. For 2552 use the hub at physical cell 1, with a single 1 at relative cell -1 and all cells further left blank. Let m=0 and m=1, respectively. Encode the right half INCLUDING the current cell by a finite word in a=00,b=01,c=10,d=11 followed by a^infinity. Trailing a padding is immaterial.

2485 starts at the hub with the empty word. For 2552 the exact first 15 queries are
`A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 F1 F0 B1`.
The head is then at cell 1, in A, with exactly cells 0 and 2 equal to 1; the word is b a^infinity.

Let k be the length of the initial b-run and w an untouched arbitrary suffix. Each b is processed by A0 B1, changing 01 to 11 and advancing two cells. The scan head is now x=2k relative to the hub. Immediately to its left are 2k ones, plus the fixed marker if m=1. The five sufficient return rules, with the original hub restored, are:

| Input | Output | Primitive cost |
|---|---|---|
| b^k d w | d^k c w | 4k+4+2m |
| b^k c c w | d^k b a w | 4k+6+2m |
| b^k c d w | d^k b b w | 4k+6+2m |
| b^k a c w | d^k d a w | 4k+6+2m |
| b^k a^infinity | d^k c c a^infinity | 4k+14+2m |

**Primitive proof of the five rules.** After the initial 2k transitions:

- d: A1 C1 writes 10 and leaves F at x. F1 traverses 2k+1 ones (plus the marker), then F0 finishes.
- cc or cd: A1 C0 D1 E0 C1 changes the four bits 10 1z into 01 0z, and leaves F at x-1. F1 traverses 2k ones (plus the marker). The bit z and all subsequent bits are untouched.
- ac: A0 B0 C1 changes 00 10 into 11 00 and leaves F at x+1. F1 traverses 2k+2 ones (plus the marker).
- all blank: A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 creates 10 10 and leaves F at x. F1 traverses 2k+1 ones (plus the marker).

For m=0, F0 writes zero at relative -1 and moves right to A at the hub. For m=1, after the extra F1 marker step F0 writes zero at relative -2 and moves right to B at the marker; B1 moves right to A at the hub. This explains the uniform +2m. None of these queries is E1. Every untouched suffix really is untouched, even if it is arbitrarily long. All return costs are positive.

## Unbounded regular language and closure

Use the language
```
(dd | cd | bb)* (epsilon | cc | b | dcc | ccc | bac) a^infinity
```

The three two-digit blocks encode ternary digits 0,1,2, respectively, in little-endian order. The six alternatives form a terminal phase. This language is independent of tape width.

Given a word in the language, take j maximal leading bb blocks. Thus 2j initial b digits are scanned and replaced by dd blocks. If a non-bb block follows, it is dd or cd: the first or third return rule increments that block to cd or bb and leaves every later block and the terminal phase unchanged. All former bb blocks reset to dd.

If all n blocks were bb, then the five rules give the following exact overflow cycle (all n blocks reset to dd):
```
epsilon -> cc -> b -> dcc -> ccc -> bac -> epsilon
```
The last arrow adds one extra dd block. For the b and bac phases one more b digit is scanned; the bac phase uses the ac rule. For cc and ccc the cc rule produces ba or bac, respectively, with trailing a padding ignored when appropriate. For dcc the d rule produces ccc. Thus closure holds for every possible input in the language, with no cb query and no unproved finite-width assumption.

Both authentic seeds belong to the language. Iterating the positive-cost rules supplies arbitrarily long assigned-transition runs, so every compatible complete machine is nonhalting. In particular these two literal cylinders have weighted Covers at every B, as mathematical claims awaiting the original-source Lean adapter.

## Exact primitive clocks

Let n count ternary blocks. Starting at (dd)^n with empty terminal phase, each complete ternary sweep takes 3^n macro returns (including overflow). Each block j=0,...,n-1 is incremented 0->1 and 1->2 exactly 3^(n-j-1) times each; their combined cost excluding marker is (16j+10) per such pair of increments. Put
```
S(n) = sum_{j=0}^{n-1} (16j+10) 3^(n-j-1)
     = 9*3^n - 8n - 9.
```
The closed form follows from S(0)=0 and S(n+1)=3S(n)+16n+10. The six overflow costs excluding marker are 8n+14, 8n+6, 8n+18, 8n+4, 8n+6, 8n+10. Hence moving from (dd)^n to (dd)^(n+1), both with empty terminal phase, costs exactly 6*3^n returns and (54+12m)*3^n+4 primitive transitions.

For 2485, the A hub with precisely 4n consecutive ones starting at the hub (all other cells blank) is reached at primitive time
```
T_2485(n) = 27*(3^n-1)+4n       (n>=0).
```
For 2552 the actual blank-root enters phase b at time 15; the hypothetical empty marker hub would reach b in 16+8=24 moves. Thus the same counter after this authentic entry reaches the marked A hub with 4n ones to its right including current cell at time
```
T_2552(n) = 33*(3^n-1)+4n-9     (n>=1).
```
The marker at relative -1 is additional. These are exact attained configurations, not asymptotic fits or inferred physical halting times.

## Reproduction and integration

Run `node check_ternary_counter.cjs`. The diagnostic checks 7,502 finite primitive returns against the five rules (both F0 variants, k<=10, all suffixes of up to three paired digits for the arbitrary-tail rules), the exact blank entry, and the clock and language through n=8 (19,680 and 19,678 macro returns). The unbounded conclusion rests on the exhaustive symbolic cases, not this finite diagnostic.

Next: port the five finite arbitrary-tail turn lemmas, parametric F sweep, and the six-phase ternary-block grammar to the existing Raw132LDRunBridge/Agent46CanonicalCut interface. Export the two exact table Covers and graft them into D1=0LE. The other hard leaves 923 and 1106 and the prior 2551 acceptance remain distinct obligations. No full D1 child, Raw132 parent or Canonical37 decrement is claimed.
