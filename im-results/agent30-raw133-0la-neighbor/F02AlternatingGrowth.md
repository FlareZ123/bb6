# Exact blank-orbit growth for the Raw133 F02 B1-hole table

**Result (paper proof):** Every completion of the partial table
`1RB0LF1RC---0RD0RE1LE1RC0LA0LD1LA0LC`
runs forever on the blank tape. This is an all-time induction, not an extrapolation from finite simulation. Lean source acceptance and receiving-cut integration remain outstanding.

## Notation and local transfers

Write a configuration as (state, left zipper, right zipper), both words in head-near order, with the scanned cell included as the first bit of the left zipper. Empty words represent blank continuation. Put P=10 and Q=01. All unshown tape is blank. The table is A: 1RB,0LF; B: 1RC,hole; C: 0RD,0RE; D: 1LE,1RC; E: 0LA,0LD; F: 1LA,0LC.

The following elementary identities follow by executing the indicated transition rows. L,R are arbitrary untouched suffixes. Concatenation is implicit.

| Steps | Input | Output |
|---|---|---|
| 4: A0 B0 C1 E0 | (A,0L,0PR) | (A,011L,0R) |
| 2: A0 B0 | (A,0L,00R) | (C,011L,R) |
| 2: C0 D1 | (C,0L,PR) | (C,0PL,R) |
| 4: C0 D1 C1 E1 | (C,0L,111R) | (D,0QL,0R) |
| 2: D0 E1 | (D,0QL,R) | (D,0L,QR) |
| 3: D0 E1 D1 | (D,011L,0R) | (C,01L,1Q R) |
| 2: A1 F0 | (A,1QL,R) | (A,1L,PR) |
| 4: A1 F1 C1 E0 | (A,111L,PR) | (A,0L,00PR) |

For the third bridge identity (D0 E1 D1), the right input is a leading zero; the output is 101R. It is also valid when R is empty. The two A0 rows above work unchanged with an empty left zipper in place of a single zero (L empty). The A1 F1 C1 E0 identity also works when the right word begins with 1 rather than a full P, yielding two leading zeros followed by the unchanged right word. These are literal finite transitions, and none consults B1.

## Phase I: preparation

At exactly 10 transitions from blank the configuration is (A,empty,0P01).
Define S(n)=(A,empty,0 P^n 0 1^m), where n>=1 and m=floor(3n/2).

Starting at S(n), use the first identity n times, then the second identity. The result is (C,0 1^(2n+2),1^m), at cost 4n+2.

## Phase II: consume triples

Write n=2k+r, r in {0,1}; m=3k+r. For j>=0 and ell>=2, the following transfer has cost 4j+9:
(C,0 1^ell,P^j 111 W) -> (C,0 1^(ell-1),P^(j+2) W).

Indeed C0/D1 forward pairs transfer P^j to the left (2j steps); C0,D1,C1,E1 adds Q to the left and writes a leading 0 on the right (4 steps). Rewrite the left alternating prefix as Q^(j+1) followed by the remaining ones (the boundary bit rotates). Then D0/E1 reverse pairs transfer it to the right (2j+2 steps); D0,E1,D1 performs the last bridge (3 steps). The exact result is the displayed configuration, with one fewer left one. The repeated local loops are valid for arbitrary untouched W; the rotation uses 1 Q^j = P^j 1.

Apply this transfer k times with j=2i at iteration i=0,...,k-1. The left length before the i-th transfer is 2n+2-i >= 2. At cost 4k^2+5k the result is (C,0 1^ell,P^(2k) 1^r), ell=2n+2-k.

## Phase III: terminal transfer

Execute C0/D1 forward pairs 2k+r=n times (if r=1, the last pair reads the final 1 followed by an implicit blank). The state is (C,0 P^n 1^ell,empty). Then C0,D0,E0 yields (A,P^n 1^ell,01). Rotate the prefix as 1 Q^n 1^(ell-1); A1/F0 reverse pairs n times yield (A,1^ell,P^n 01). Since ell>=3, A1,F1,C1,E0 returns (A,0 1^(ell-3),00 P^n 01).
Total phase cost 4n+7.

## Phase IV: refill the terminal one-run

For a>=1, b>=1, the exact transfer at cost 4n+9 is
(A,0 1^a,00 P^n 0 1^b) -> (A,0 1^(a-1),00 P^n 0 1^(b+1)).

Use A0/B0 (2), C0/D1 forward pairs n times (2n), C0/D0/E0 (3), A1/F0 reverse pairs n times (2n), A1/F1/C1/E0 (4). The C0/D0/E0 bridge sees a zero before the terminal one-run; it produces right prefix 01^(b+1), leaving the old ones untouched. After the reverse pairs the left zipper is 1^(a+2). The final bridge removes three ones and restores scanned 0.

For a=0, follow the same first 4n+5 steps, leaving (A,11,P^n 0 1^(b+1)). The final bridge is instead A1,F1,C0,D0,E0 (5), which returns (A,empty,0 P^(n+1) 0 1^(b+1)). This last transfer costs 4n+10 and does not consult the undefined row.

Phase III leaves a=ell-3=2n-k-1 and b=1. Use the first transfer a times and the last once. The new terminal run has b'=a+2=2n-k+1=floor(3(n+1)/2). Thus the output is precisely S(n+1).

Combining the phases, the exact positive return cost is
8n+10+4k^2+5k+(a+1)(4n+9).
This proves by induction that arbitrarily long prefixes of the original blank orbit avoid B1; all 25 ordinary-or-halt assignments of B1 share that orbit. The corresponding nonhalting Cover needs no numerical upper bound.

## Reproduction and status

`verify_f02_growth.py` reproduces the return and constituent transfer checks with the literal zipper semantics, without any external dependencies. The finite checks are diagnostics; the proof is the local identities and their arbitrary-length composition above. The existing `SweepPumping.lean` supports these same framed left/right transfers and `never_of_growth`; a Lean formalization should use those interfaces rather than add any trusted mechanism. No global decrement claimed.
