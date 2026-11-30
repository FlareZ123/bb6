# Raw55 E1=1LF, F0=0LE: three two-hole nonhalting sweep cylinders

**Claim (constructive paper proof).** Every compatible completion of any of these three exact partial tables is nonhalting, independently of A1 and B1:

| Variant | Literal table | Epoch cost |
| --- | --- | ---: |
| ldle | `1RB---_1RC---_0RD0LD_1LD0RE_0LA1LF_0LE0LE` | 14k+30 |
| ldre | `1RB---_1RC---_0RD0LD_1LD0RE_0LA1LF_0LE0RE` | 16k+34 |
| lfre | `1RB---_1RC---_0RD0LF_1LD0RE_0LA1LF_0LE0RE` | 16k+34 |

The three cylinders are disjoint and contain 3·25² = **1,875** physical completions. This does not count distinct TNF representatives or establish a five-hole parent Cover. A source-connected Lean proof candidate is [Raw55LF0LEThreeSweeps.lean](Raw55LF0LEThreeSweeps.lean), importing the original `SweepPumping` bridge; the shared compiler gate has been dispatched. No local Lean compilation was possible because container.exec returned ClientError and python.exec returned TooManyActiveSessionsError before commands ran.

## Exact word proof

Use the source zipper convention: q(L,R) has the scanned symbol at the head of L, R excludes it; the unrepresented tails are zero. Let I=1010, B=1011, O=0101, and let the section be

    S(k) = A([], 00 I^k B), k >= 0.

From blank, all three tables enter S(0) after exactly 11 primitive transitions. They have the following exact finite-stack identities. X and Y denote completely arbitrary finite tails; the rewritten prefixes are sufficient for every read, so these are local word rewrites, not tests of finitely many k.

| Input | Output | Steps |
| --- | --- | ---: |
| A(0X, 00 I Y) | A(0 B X, 00 Y) | 10 |
| A(0X, 00 B) | A(01 B X, 0) | 15 |
| A(01X, 0) | E(11X, 011) | 8 |
| E(11X,Y) | E(X,01Y) | 2 (ldle), 4 (ldre/lfre) |
| E(BX,Y) | E(X,OY) | 4 (ldle), 6 (ldre/lfre) |
| E([],Y) | A([],0Y) | 1 |

The first A0 action sees the same scanned zero with either [] or [0] on the left, and both produce precisely the same successor zipper. Thus iterate the first row k times using an explicit initial [0], then the second: the rightward transfer reaches A(01 B^(k+1),0) in 10k+15 moves. The eight-step turn and left-pair transfer give E(B^(k+1),01011). Iterate the fifth row k+1 times to obtain E([],O^(k+1)01011). The last row gives A([],0 O^(k+1)01011). The word identity 0 O^n 01011 = 00 I^n B (rotate one zero past n copies of 101) yields S(k+1).

The cost is 10k+15+8+c+d(k+1)+1, with (c,d)=(2,4) or (4,6). Both costs are positive for every k. Consequently the authentic blank computation has unbounded legal live prefixes and never queries A1 or B1. All completions share these live prefixes. This is a proof for arbitrary k; the finite replay below is supporting arithmetic validation.

## Reproduction and receiving boundary

[The symbolic replay](raw55_lf0le_three_sweeps.py) checks all six local identities, the seed, and the empty-left first action case using opaque tail markers. It also checks 40 complete epochs per variant and enumerates all C1/F1 choices for this specific word calculus. The exact same symbolic checks passed in a JavaScript tool runtime. The enumeration finds only the three variants listed above for these precise word shapes and a per-fragment search cap of 120. It is not a completeness claim for other grammars.

A source-independent exact-bit-stack partition at cap 1000/lookback 32 of the five-hole parent `1RB---_1RC---_0RD---_1LD0RE_---1LF_0LE---` produced 3,192 open leaves, 30,752 cycles, 18,106 last-hole leaves, and 2,263 split nodes; the first 53 saved FAR seeds covered 2,358 opens. These three literals occurred at zero-based open indices 73, 84 and 155. **These indices are discovery data only**: before registering them in the receiving original-source audit, rederive the exact literal from the generated manifest and compare all twelve slots. The current expanded community list (1,094 literal rows) had no exact compatible literal for any of the three; no external novelty claim follows from that test.

The remaining obligation is to compile the source candidate, consume these exact three theorems in the LF0LE partition, and finish all other unresolved leaves. Do not promote the parent or change Canonical37 on this evidence alone.
