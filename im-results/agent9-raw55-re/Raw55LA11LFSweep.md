# Raw55 E1=1LA, B1=1LF leaf 11: two-phase sweep recurrence

**Mathematical claim.** Every completion of `1RB0LE_1RC1LF_0RD0RC_1LD0RE_0LB1LA_---0LA` is nonhalting. The sole unspecified transition F0 is never queried. This is a paper-level constructive proof with an original-source Lean proof candidate, [Raw55LA11LFSweep.lean](Raw55LA11LFSweep.lean). The exact source gate is required before consuming it in a Cover. Local container and Python execution returned ClientError before any command ran; the shared standalone source-closure workflow is the intended focused compiler fallback.

## Exact section map

Write A(L,R) for state A, left stack nearest first excluding the scanned cell, and right stack including the scanned cell. Finite words have implicit zero tails. Let
- B = 0011;
- P = 0^17 11 00;
- Q = 0^12 11 0^7;
- P(n,K) = A(P B^n, 0 1^K), Q(n,K) = A(Q B^n, 0 1^K).

For n >= 1 and K >= 30, the exact maps are

`P(n,K) -> Q(n+2,K+4)` in **8K+26n+378** primitive moves,

`Q(n,K) -> P(n+2,K+4)` in **8K+26n+388** primitive moves.

Consequently P(n,K) returns to P(n+4,K+8) in **16K+52n+850** live moves. A direct blank-start replay reaches P(37,104) after exactly **31,727** live moves. The first full epoch costs 4,438, reaching P(41,112) at 36,165. Thus induction proves arbitrary live prefixes independently of the unknown F0 move.

## Derivation and reproducibility

The source uses the original `SweepPumping.Z0` representation, whose left list **includes** the scanned symbol; its right list excludes it. The section definitions parameterize n as n0+1 and K as k0+30, eliminating natural subtraction. All claims are exact finite-list equalities, not trailing-zero equivalences.

The long right-boundary primitive sweep is A(L,00 1^K) -> A(1L,0 1^(K+2)) in 2K+7 moves. C clears K ones moving right; D writes K+2 ones moving left; D1/E1 return to A. The proof independently inducts on C1 and D0 runs. Four such long sweeps, with lengths K,K+1,K+2,K+3, are embedded in nine fixed-prefix chunks (the other five chunks are literal finite runs with an arbitrary protected left tail and symbolic right-run length).

The preparation stages take 8K+321 (P) and 8K+331 (Q). In source zipper notation they both reach l=01011 X, r=1 T, where X=B^(n-1), and the symbolic T is `tailP` or `tailQ`. The exact first-symbol-preserving left-block transfer in 16 moves is
`(l=01011 B X,r=1 T) -> (l=01011 X,r=11101 T)`.
At the blank left boundary the corresponding final transfer yields l=01. Thus n transfers take 16n and yield r=(1110)^n 1T. The 11-step turn gives l=0, r=11 (0111)^n 01T, by the elementary word rotation 0(1110)^n=(0111)^n0.

The right sweep transfers one 0111 block in 10 moves:
`(l=00 X,r=11 0111 T) -> (l=00 B X,r=11 T)`.
The first block has a separate blank-boundary check with l=0. After n blocks, l=00 B^n and r=1101T. A 46-step finite finish gives the opposite section with two additional B blocks and K+4 ones. Adding the exact costs proves the maps above. No extrapolation from finite values of n or K is needed for this argument. The source contains explicit 512-step-or-smaller blank-entry checkpoints.

## Integration boundary

This leaf is the previously sole unclassified open in the B1=1LF candidate partition of E1=1LA. Its acceptance is not alone a whole subparent Cover: integrate the exact table identity into the disjoint candidate witness bank and run the original-source full-child gate. Do not count any global Canonical37 decrement until the complete Raw55 parent and its consumer are accepted.
