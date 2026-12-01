# Raw55 LF1LB leaf 156 — exact affine pumping proof

**Result (paper proof with finite replay certificate; not yet Lean/source accepted).** All completions of the exact one-hole table
`1RB0RF_1RC0LB_0RD1RA_1LD0RE_---1LF_1LB1RA`
are nonhalting. This closes the last mathematically undecided open ID of the LF1LB discovery partition. The separate ID 2266 counter proof also still needs its source gate. The full five-hole child Cover and global integration are distinct obligations.

## Family and theorem

Use the exact A/B run-list semantics proved in [Raw55LF1LB156Macro.md](Raw55LF1LB156Macro.md). A left token is a positive one-run; right token `100g+m` denotes `0^g1^m`. Both stacks are nearest-first. Put U=203, V=303 and D=503. Define S(n) for n≥0 by
- phase A, left stack [1,2];
- right stack `[3,603,U] (UV)^(4+11n) D^(15+36n) [203,306,103,503,903,206]`.

The blank machine reaches S(0) after exactly 19,533 primitive defined transitions. The exact epoch identity is

```
S(n) -- 129982 + 119328*n primitive transitions --> S(n+1).
```

The epoch includes 176 B-bottom returns and 19,679+18,216*n defined macros. The time formula is positive for every n. No query of E0 occurs anywhere inside the epoch. Iterating the identity gives arbitrarily long defined live prefixes for the partial table; hence all compatible fillings of E0 are nonhalting.

## Six protected transfer caps

In each cap X and Y are arbitrary untouched suffixes. A left or right token list concatenation is denoted by juxtaposition. The cap directions are chosen to preserve a fixed frame on the source and target; the following six are all that the finite schedule uses.

| Phase | Input L | Input R | Output L | Output R | Primitive cost |
|---|---|---|---|---|---:|
| A | 1 X | (UV)^11 Y | 1 (5,4)^11 X | Y | 165 |
| A | 1 X | (VU)^11 Y | 1 (4,5)^11 X | Y | 165 |
| B | (5,4)^11 X | U Y | X | U (VU)^11 Y | 253 |
| B | (4,5)^11 X | V Y | X | V (UV)^11 Y | 253 |
| A | 1,1,4 X | 1 D^36 Y | 1,1,4 7^36 X | 1 Y | 1440 |
| B | 7^36 X | D Y | X | D D^36 Y | 504 |

For A with left top 1, reading a single U or V first increments the left top by g+1, then consumes the two remaining ones and pushes a new 1. This seals respectively 4 or 5 below the top 1, with primitive cost 5 or 10. For B with a positive-gap right head, popping a left run r≥3 inserts right token (r−2,3) at cost r+7; to retain the displayed target frame the repeated blocks alternate in the given order. The frame token is reproduced at the head, not queried beyond the cap. The exact one-D forward transfer is the following seven macros (protected X,Y omitted):

| Phase | L prefix | R prefix | Cost from preceding row |
|---|---|---|---:|
| A | 1,1,4 | 1,503 | — |
| A | 3,1,4 | 403 | 4 |
| B | 4,1,4 | 3 | 8 |
| B | 1,4 | 206 | 11 |
| A | 1,7 | 206 | 10 |
| A | 4,7 | 5 | 3 |
| A | 1,4,7 | 3 | 2 |
| A | 1,1,4,7 | 1 | 2 |

This transfers one D to one sealed left 7 at cost40; reverse B7 has cost14. The stated finite caps can also be replayed independently with protected sentinels. No variable suffix is read or written.

If a fixed cap consumes I from a source after prefix P and inserts O into a target after frame F, preserving phase/P/F, then induction on n gives a cap consuming I^n and inserting O^n at n times the cost. The remaining source I copies and already inserted O copies are just protected suffixes in each induction step. This is the universal pumping lemma, not an inference from observed growth.

## Finite symbolic epoch certificate

The frozen [certificate](lf1lb156_epoch_certificate.json) consists of six finite transfer caps and a sequence of 1,049 instructions, with 330 pump applications and 194 single-token rotations (some grouped into one instruction). Its symbolic initial right word is

```
3,603,U (UV)^2 [(UV)^11]^n (UV)^2 D^7 [D^36]^n D^8
203,306,103,503,903,206
```

where square-bracketed repeated blocks are opaque variables, both with the same arbitrary exponent n. This is exactly S(n). The verifier only permits three types of operation:

1. **Ordinary:** an exact run-list macro; any attempt to inspect an opaque repeated block is rejected. All fixed tokens remain literal. An unsafe A(3,1) is rejected.
2. **Rotate:** replace `(xW)^n x` by `x(Wx)^n`; the equality is by induction on n and does not execute any transition.
3. **Pump:** check the state, exact source prefix, repeated input block, and exact target frame against one of the six protected caps; then transfer the block by the universal pumping lemma. Charge n times the verified cap cost.

The [independent verifier](verify_lf1lb156_epoch.js) does not use the [search program](raw55_lf1lb_156_symbolic.js). It first replays each protected cap and verifies its phase, frame, output, cost and absence of a forbidden read. It then replays the frozen schedule with opaque variables, rejecting all unlicensed reads and all mismatched caps. At the endpoint it checks equality with S(n+1) by commuting adjacent matching fixed tokens through repeated blocks using the rotation identity; it never substitutes finite values of n for the universal equality. The independent primitive zipper simulation also verifies the 19,533-step entry.

Run from this directory:

```sh
node verify_lf1lb156_epoch.js
```

Expected totals: entry 19533, roots 176, baseMacros 19679, varMacros 18216, baseCost 129982, varCost 119328, uniqueCaps 6, instructions 1049. This replay passed in the V8 tool runtime. The finite computation together with the exact macro identities and pumping/rotation inductions proves the epoch for arbitrary n. It is not a finite-prefix nonhalting heuristic. The result is a paper-level proof with a reproducible finite certificate; a Lean kernel check and exact partition consumer remain required before counting a source-accepted child or a global hypothesis decrement.
