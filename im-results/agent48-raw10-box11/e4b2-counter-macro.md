# E4 B2 residual index 6: exact counter macro decomposition (partial)

Table `[8,6,11,2,17,13,11,21,4,25,2,2]`. The only missing transition is E1. The computation is not safely classifiable as nonhalting merely because it runs a very long time. The following literal run0 local identities (arbitrary untouched tails L/R) are transcribed in E4B2Counter.lean; hosted check pending.

Head-facing left list includes current bit; right excludes it. Let P=01, T=10, Q=011, Z=000111, U=011111, S=011. The A configuration is 0 P^j enc(bits) S | empty, bits least significant first, Z/U encode 0/1.

## Normal increment
For k leading U followed by Z and any tail L, the exact macro is
```
A(0 P^j U^k Z L, []) -> A(0 P^(j+1) Z^k U L, [])
cost = 10 + 4*j + 24*k.
```
This follows by 2-step entry, j 2-step C leftpair transfers (T^j 1 = 1 P^j), then:
- k=0: zeroTurn, eturn0, j+1 rightpair transfers including final aend.
- k>0: oneTurn, f111 then k-1 fu transfers, fzero; right side is now 01 Q^(2k) P^(j+1). Apply eturn1, k-1 ereturn transfers, efinish then j+1 rightpair transfers including aend.
All local rules are exact on arbitrary tails; no appeal to sampling for the symbolic composition. Lean composition and whole-machine transport remain to be implemented.

## First overflow macro
For n>=1, all bits U, the exact first overflow is
```
A(0 P^j U^n S, []) -> A(00 1^(2*j+5) Z^n S, [])
cost = 29 + 8*j + 24*n.
```
After entry and leftpair, oneTurn, f111, n-1 fu, f011 (sentinel), fover, the E configuration has empty left and right 01 Q^(2n+1) P^(j+1). eoverstart, n-1 ereturn, eoverlast, j eones, eoverend yield the stated macro.

For j=3m>0 the second macro applies fstart, 2m+1 f111 transfers, fzero (n>=1), eturn1, m ereturn transfers, efinish, aend. It takes 34+24m moves and yields A(0 P Z^(m+1) U Z^(n-1) S, []). For j=0 the first overflow result is already a normal word (no second macro needed).

## Authentic trajectory and next obstruction
At ordinary step 952 the literal blank trace is A(0 P^11 Z^5 S, []). The normal macro 31 times reaches j=42, all 5 bits one, at step 5110. First overflow at 5595; second at 5965: j=1, 20 bits, numeric value 2^15. Then exactly 1,015,807 normal increments (sum trailing-one counts = 1,015,788) reach j=1,015,808, all 20 bits one, at ordinary step 2,063,764,297,059. First overflow at 2,063,772,424,032. This is a derived macro prediction, not a fully source-accepted finite trace. j=2 mod 3 now: the special F remainder-one rule creates E with left 00111 L instead of 0111 L. It generates an internal malformed marker; small synthetic inputs j=2,5,8,11 and n=1 reach E1 after 221,459,1089,3079 steps, respectively. These experiments do NOT prove the actual large case halts. Need extend macro language with internal marker and prove termination or growth; a mere finite FAR search is not sufficient. Actual total is still unknown. No branch-cover reduction claimed for this row.

The sibling residual index 8 has a different four-cell counter and similarly needs an extended overflow grammar. Do not retry the same FAR parameters or classify either by long simulation.


## Resolution of the internal marker (mathematical composition, not yet Lean-composed)

Let M=0110111. For j=3m+2 and n>=1, the first overflow result A(00 1^(2j+5) Z^n S,[]) is followed by fstart, 2m+2 f111, frem1, emarker, m ereturn, eoverlast, eoverend. The exact second macro has cost 53+24m and produces
A(0 U Z^(m+1) M Z^(n-1) S,[]).
The new bit counter has k=m+2 bits (value 1), j=0, and a marked tail. For the actual j=1015808, m=338602, k=338604, n=20. The malformed word is therefore not an unbounded recurrence obstacle.

Normal increments preserve the marked tail. When k bits are all one and the marker is followed by Z L, use entry, j leftpair, oneTurn, f111, k-1 fu, two f011 (M=0110111), frem1, emarker, k ereturn, efinish, j+1 rightpair including aend. The exact macro is
A(0 P^j U^k M Z L,[]) -> A(0 P^(j+1) Z^(k+1) M L,[])
cost 10+4j+24(k+1).
This consumes one Z after M and adds one low bit. When the marker is followed directly by S, the same leftward part ends in finalMarker instead of frem1: it reaches state E reading 1 after
2+2j+4+7(2k+1)+6 = 19+2j+14k moves. It does not evaluate the missing E1 transition. Both new local identities are transcribed in E4B2Counter.lean. Thus the abstract counter recurrence reaches the first missing transition after 19 marked overflows and one final carry, all finite. At each stage normal increments number 2^k-1-v, so no simulation of exponentially many steps is needed. k starts at 338604 and ends at 338623. A loose bound on the first-hole time is 2^677300 (sum costs of <2^338629 normal/overflow macros each costing <2^338640 plus finite initial phase). To turn this into a source coverage theorem, compose the exact local lemmas and carry-count induction, then apply last-hole semantics: if E1 halts it halts at that first query, otherwise the completion has no halt transition anywhere and is nonhalting. A source comparison with the certified champion is required; do not lower frontier based solely on this mathematical derivation. No claim yet about sibling B2 index8.
