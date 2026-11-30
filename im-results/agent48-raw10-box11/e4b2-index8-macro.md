# Raw10 Box11 E4/B2 index 8: finite first-hole proof by marked binary-counter acceleration

**Mathematical result (not yet a Lean-accepted composite theorem):** the authentic blank orbit of partial table `[8,22,11,2,17,13,11,8,4,25,14,2]` reaches its sole missing transition E1 for the first time at ordinary step **2679889793001863515356345742545731482773**. Filling E1 with halt gives the exact halting time one greater; the other 24 fills have no halting transition at all. The original source Cover, weighted conversion and comparison to the champion still need kernel acceptance. No parent/global decrement is claimed here.

The literal table is `1RB0RF_1LC0RA_0LE0LD_1LC1RB_1RA???_0RD0RA`. The exact source local identities are transcribed in [E4B2Index8.lean](E4B2Index8.lean). [verify-e4b2-index8.cjs](verify-e4b2-index8.cjs) uses opaque tail sentinels to check all 17 local equalities and the blank seed, and independently tests 90 small marked-overflow instances. Unlike finite-prefix simulation, the proof below composes local identities at arbitrary lengths.

## Notation and local identities

A configuration is state Q with head-facing left list (including current bit) and right list. Empty lists supply blank zeros. P=01, U=0111, Z=0001, S=011, N=011001. In the following, L,R are arbitrary untouched tails. The right-list symbol images are P'=10 and U'=1110.

| Name | Moves | Input Q(left;right) | Output |
|---|---:|---|---|
| entry | 2 | A(0 L; ∅) | C(1 L; 1) |
| leftP | 2 | C(101 L;  R) | C(1 L; 10 R) |
| leftU | 8 | C(10111 L;  R) | C(1 L; 1110 R) |
| zeroTurn | 6 | C(10001 L;  R) | A(00111 L;  R) |
| rightZ | 4 | A(0 L; 1110 R) | A(00001 L;  R) |
| rightP | 2 | A(0 L; 10 R) | A(001 L;  R) |
| rightEnd | 2 | A(0 L; 1) | A(001 L; ∅) |
| overflowStart | 13 | C(1011;  R) | A(101011; 0 R) |
| overflowZ | 4 | A(101 L; 01110 R) | A(1010001 L; 0 R) |
| overflowPair | 12 | A(101 L; 01010 R) | A(1010111 L; 0 R) |
| overflowEvenEnd | 12 | A(101 L; 01) | A(0010111 L; ∅) |
| overflowOddEnd | 19 | A(101 L; 0101) | A(0011010111 L; ∅) |
| markedStart | 9 | A(001101 L; ∅) | C(1 L; 101101) |
| markedFinish | 16 | A(0 L; 101101) | A(001011101 L; ∅) |
| markerCreate | 14 | A(101 L; 0101110 R) | A(100010111 L; 0 R) |
| markerPair | 12 | A(100010111 L; 01010 R) | A(1010110010111 L; 0 R) |
| markerHit | 8 | C(1011001 L;  R) | E(1 L; 010110 R) |

Each identity follows from at most 19 literal transitions; none consults E1. For markerHit the destination is E with current symbol 1, so it stops exactly at the missing query. In particular no opaque tail is read. The seed at step 96 is A(0 P Z U Z S; ∅).

## Normal counter with an optional inert internal P

The normal configurations have A(0 P^j W S; ∅), where W is a word in Z,U, optionally with a single P between the first and second digits. Digits are little-endian. If not all digits are U, the next macro adds one to their binary value, keeps the internal P at the same digit boundary, and increases j by one. If k is the number of trailing one digits, the exact cost is

    10 + 4j + 12k + 4e,

where e=1 if the internal P is crossed by the carry, else 0.

Proof: entry and j leftP consume the prefix; leftU consumes each leading one digit, with a leftP at the internal marker if reached. zeroTurn changes the first zero to one. The reverse sequence of rightZ and rightP restores leading digits as zeros and preserves the internal marker. Finally rightEnd consumes the final 1. Costs: 2+2j+8k+2e+6+4k+2e+2j+2. The arbitrary untouched suffix is unchanged. This works even if the P lies inside the unvisited suffix.

## Overflow without an internal marker

When W=U^n, entry, j leftP, n leftU, overflowStart yield A(101 S; 0 (1110)^n (10)^j 1). Apply n overflowZ. For j=2m, apply m overflowPair followed by overflowEvenEnd. For j=2m+1, apply m overflowPair followed by overflowOddEnd. Thus

    j=2m:   A(0 P^j U^n S; ∅) -> A(0 P U^(m+1) Z^n S; ∅)
            cost 8j+12n+27
    j=2m+1: A(0 P^j U^n S; ∅) -> A(001101 U^(m+1) Z^n S; ∅)
            cost 8j+12n+28.

The odd prefix is special. If n≥1, markedStart, m+1 leftU, zeroTurn, m+1 rightZ and markedFinish give

    A(001101 U^(m+1) Z^n S; ∅)
      -> A(0 P U P Z^(m+1) U Z^(n-1) S; ∅)
    cost 31+12(m+1).

It inserts exactly one inert internal P.

## The marked overflow terminates

Suppose j=2m+1 with m≥1 and W=U P U^a, a≥1. Apply entry, j leftP, leftU, leftP, a leftU and overflowStart. This gives right word 0 (1110)^a 10 1110 (10)^j 1 with left 101 S. Apply a overflowZ, markerCreate and markerPair (consumes first two prefix pairs). Apply m−1 overflowPair and then overflowOddEnd. The result is

    A(001101 U^m N U Z^a S; ∅)
    cost 8j + 12(a+1) + 40.

Now markedStart, m leftU, markerHit yield E(1 U Z^a S; 010110 (1110)^m 101101), with first missing query. Cost 9+8m+8=4j+13. All preceding local identities are defined; no earlier E1 occurs. This is a complete first-hole route for all such odd marked overflows, not a heuristic growth extrapolation.

## Authentic orbit and exact primitive clock

At step 96, j=1, n=3, value 2. For five normal increments, sum of j is 15 and sum of trailing-one counts is 3. Therefore step 242 has j=6,n=3,value 7. The even overflow costs 111; step 353 has j=1,n=7,value 15.

The next 112 normal increments have sum of j=6328 and sum of trailing-one counts 109. Step 28093 has j=113,n=7,value 127. The odd overflow costs 1016, arriving at step 29109 with prefix 001101 and U^57 Z^7 S. The special marked initialization costs 715: step 29824 has j=1, 65 digits, value v=1+2^58, and a single P after the first digit.

Let d=2^65−2^58−2=36605257771267391486, the number of remaining normal increments until all 65 digits are ones. The final j=d+1 is odd and ≥3. The sum of trailing-one counts is d−63: for each binary increment t→t+1, trailing ones equal 1+popcount(t)−popcount(t+1), so the sum telescopes from weight 2 to weight 65. Exactly d/2 increments cross the marker (odd low bit). Hence the marked normal phase costs

    10d + 4*d(d+1)/2 + 12(d−63) + 4*d/2
      = 2d² + 26d − 756.

The final marked overflow has a=64, cost 8j+820; the terminal macro costs 4j+13. The exact first-hole query is therefore

    29824 + 2d² + 26d − 756 + 8(d+1)+820 + 4(d+1)+13
      = 2d² + 38d + 29913
      = 2679889793001863515356345742545731482773.

The unique halting completion halts at 2679889793001863515356345742545731482774 primitive transitions; the other completions contain no halt instruction. No astronomical trace is needed.

## Acceptance boundary

The source local identities and exact table equality await the focused existing CI target; full Lean induction for arbitrary normal words, the overflow composition, exact clock, source last-hole lift, and weighted Cover are still pending. Keep this in im-results. This resolves the mathematical obstruction in index 8 if the local/source compilation confirms the translation. Index 6's separately derived marked counter proof still needs the same source lifting. Neither the global BB(6) value nor the complete parent Cover follows yet.
