# Row 8: exact run-length reduction, not yet nonhalting

Table `1RB1LA1RC0LB0RD1RE1LB---0LA1RF1RB0RE`. Undefined D1. Z(q,L,R) uses nearest-first words, L includes the scanned cell, zero padding implicit. At step 20: Z(F,11111,10). Let S(R)=Z(F,11111,R).

## Exact kernels
The following hold for arbitrary finite tails X,Y and bit b, with primitive cost t. They are encoded in Raw30OneREZeroLAR8.lean.

| Initial (q,L,R) | Result | t |
|---|---|---:|
| F,1X,1bY | F,b10X,Y | 2 |
| F,1X,011bY | F,b1111X,Y | 6 |
| F,0X,0000Y | A,1111X,0Y | 7 |
| F,1X,0000Y | A,1111X,0Y | 9 |
| F,0X,1Y | B,X,00Y | 3 |
| A,0X,1Y | B,X,00Y | 3 |
| A,1X,Y | A,X,1Y | 1 |
| B,1X,Y | B,X,0Y | 1 |
| B,0X,000Y | A,111X,0Y | 6 |
| A,00X,111Y | F,11111X,Y | 9 |

Consequently A sweeps any run of n ones to n ones on the right, and B sweeps any run of n ones to n zeros, both in n steps. In particular
Z(B,1^(k+1)0X,00Y) -> Z(A,111X,0^(k+1)Y) in k+7 steps for arbitrary k>=0. These are all-length identities, not bounded regression observations.

## Reduction of a large class of S epochs

During F1 right scan the left remainder X is in (10 | 1111)* 1111. Each 11 advances with 10 prepended, and each 0111 advances with 1111 prepended. Scan can end in F0 when 10 or 0110 is read. Then X consists of singleton-zero-separated one runs m_1,...,m_k, with all but the last m_i=1 mod 4 and m_k=0 mod 4, m_k>=4. Each m_i>=1. When F0 right begins 1, use enterB, eraseRun, sweepA, and alternate until the last run. This returns to S: every erased run creates a gap of length m_i; an interior copied run creates m_i+2 ones (the added 3 ones minus the 1 consumed by the next A0); at the blank end the finish kernel consumes 3 leading ones. In particular the left final run is the leading output one-run of length m_k or leading zero-run of length m_k, depending on parity of the number of left runs. For F0 with right 0000Y (or F1 with same prefix), use enterA / enterA1. The first copied run then starts with 4 additional ones instead of 3; if nonterminal its output length is m_1+3. This case consumes three zeros from the right, leaving 0Y. Continue alternating and finish as above.

These rules cover every observed epoch after the short seed exception; **not a proof of closure on the orbit**. In particular F1 encountering 001 reaches D1; need prove the reachable right words exclude it and that F0 only uses the two listed reset guards. The special F1 guard 010 can also be handled, but was not needed in sampled orbit. An unproved claim of all-time nonhalting would be invalid.

## Empirical guide to the remaining invariant
In sampled S words, internal zero gaps have length 1 mod 4; initial zero gaps length 0 mod 4. Separate the right word into segments of one-runs separated by unit zeros, with longer zero gaps separating segments. A right scan started at a positive even leading run crosses following odd runs of length >=3 and stops at first subsequent even run; a positive odd leading run stops immediately. Need ensure that a long finite gap is never first reached in F1 (the observed long gaps at either F0 or F1 have length 0 mod 4, with F1 only at leading zeros). For nonterminal head segments beginning even, observed at least one later even run; inactive segments before long gaps mostly consist of 3 mod4 runs, optionally first 2 mod4 and final 0 mod4. Do not equate this sampled language with an inductive one. Exact rewrite dynamics from kernels above should make a run-level grammar feasible. The terminal infinite zero gap is a separate case.

For reference S words at steps 20,59,85,131,195,298,324,370,432,524,625 are respectively:
1; 0^4 1^4; 1^5 0 1^4; 1^4 0 1^3 0 1^3; 1^4 0 1^12; 0^4 1^3 0^5 1^3 0 1^3 0 1^4; 1^5 0 1^3 0^5 1^3 0 1^3 0 1^4; 1^4 0 1^3 0 1^2 0^5 1^3 0 1^3 0 1^4; 1^4 0 1^12 0 1^3 0 1^3 0 1^4; 1^4 0 1^7 0 1^3 0 1^3 0 1^2 0 1^3 0 1^4; 0^4 1^3 0^5 1^3 0^13 1^2 0 1^4.


**Source gate accepted:** [47500770460](https://github.com/FlareZ123/bb6/actions/runs/47500770460), source `a957a1f3539696e7847551553e321bfd3fc1f8f5`, artifact `15924736630`, SHA256 `2f2050879dddb7fa40a01100d8b6c87d5445204759e8d727c0dee9bd108af90a`. The sweep lemmas are accepted; no all-time `never` theorem is asserted.

## Complete prefix partition for F1 (supplement)
The following three additional symbolic kernels were replayed with opaque tails, completing the F1 right-prefix partition together with 1b, 011b, and 0000 above:

- Z(F,1X,010Y) -> Z(A,111X,0Y) in 6 steps (uses one fewer extra one than the 0000 entry; no hole).
- Z(F,1X,0001bY) -> Z(F,b11111X,Y) in 9 steps. This adds five ones, not four; the simpler scan-stack grammar must exclude this guard or be enlarged.
- Z(F,1X,001Y) -> Z(D,1011X,Y) in 5 steps (next scanned slot D1, genuinely undefined).

Hence for F1 the only immediate unsafe prefix class is 001, and other exits have exact symbolic semantics. The three supplemental kernels are direct transition identities, not part of the CI-accepted sweep source above. In particular proving only that right gaps are 1 mod4 is insufficient unless the phase/preceding-run conditions also prevent 001 and preserve the scan stack. The 010 branch can be incorporated by using the ordinary A sweep starting with three extra ones rather than four.
