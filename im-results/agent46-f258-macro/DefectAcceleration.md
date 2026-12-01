# F258 normalized defect acceleration (2026-12-01)

Intermediate computational result, not a nonhalting certificate. Literal live representative 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC. Start from the exact prefix macros in F258Macro.lean. Coordinates: cut h, normalized tape w[i] = physical bit XOR (i<h); at initial E, h=0, w[-3..-1]=001, exterior left ones/right zeros. The nine safe macros have the following actions (patterns in normalized nearest-first order):

|Mode/prefix|Cut change|Flip|New mode|Primitive steps|
|---|---:|---|---|---:|
|A 1|+1|none|A|1|
|A 010|+3|none|A|3|
|A 011|+2|h+2|E|5|
|A 001|+2|none|E|3|
|A 0000|+3|h+2|E|4|
|E 0|-1|h-1|E|1|
|E 100|-3|h-3|E|3|
|E 101|-2|none|E|4|
|E 11|-1|h-2|A|2|

A 0001 is the only dangerous branch. In the normalized tape, long alternating intervals need no bit changes. In A, two consecutive bulk macros consume four alternating bits, with either order of the 1 and 010 rules, total primitive cost four. In E, k consecutive 101 rules consume 2k bits with a 2k+1-bit alternating context ending on the left in 1. Their cost is 4k. The simulator stores equal-neighbor edges and the exterior boundaries, and makes each nonbulk flip a local two-edge update. These identities follow by substitution into the exact macro table; the optimized C++ implementation is not a Lean theorem.

Reproduce: g++ -O3 -std=c++17 f258_defects.cpp -o f258_defects
Then ./f258_defects 100000000000 and compare ./f258_defects 1000000 plain with ./f258_defects 1000000. The latter agree on head, mode, normalized tape and counts, and an independent stack interpreter agreed on all nine counts and primitive cost (2,959,699) after 1,000,000 macros.

At 100,000,000,000 macros:
- 299,983,640,575 primitive steps, no danger.
- span -481765:5429, 566 stored equal-edge defects.
- 13,522,807 bulk operations, 18,618,762 nonbulk events.
- counts in table order 25001880232,24995703024,2419290,998885,1549,1998572,3600950,49989977774,3419724.
- wall time 5.416 s in local container (environment dependent).

Related discovery attempt: factored macro-aware SAT for stable-blank deterministic two-stack summaries gives UNSAT for equal-size 2..7 pairs, timeouts for 8 and 9 at 12 seconds. Alternating-run summaries with short lengths exact and long lengths modulo four did not produce a certificate (small summaries reach abstract danger, larger ones exceeded 1M abstract states). These are discovery outcomes only, not proofs of any machine verdict. The normalized tape sometimes contains 0001 outside an active A context, so forbidding that substring globally is not an invariant. Defect count grows slowly, but has no proved bound. Coordinate with Agent35's normalized-domain approach rather than repeating these searches.
