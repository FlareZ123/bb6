# H272: endpoint-only weighted bound, without an exact clock certificate

**Claim (mathematical derivation, not yet kernel-checked in this repository).** On the exact H272 accelerated map, every live rule strictly increases the sum of its two coordinates by at least 3. A cubic potential bounds the full absolute accumulated clock correction using only the terminal endpoint. Consequently the original-source halting-only theorem's endpoint already implies a weighted score strictly below 2^270, without computing the rule count or any modular costs. This removes the exact-cost checker from the *required* proof interface for the Raw133 leaf. It does not port the halting-only checker to Lean, discharge the local Cover, or reduce the accepted global roster.

## Exact map and proof

Use upstream [Map.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/base/theories/Map.v) at pinned revision 3b96086164e96262122e230006869938cc01b294. The table is `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`. Its invariant is even a≥6, b≥1. The start section is (6,1), reached in 35 raw transitions. Let S=a+b. The live cases of aStep in its literal priority order have increments:

| Guard / subcase | S'−S |
|---|---:|
| b>a+3 | 3 |
| b=1, a mod 4=2 / otherwise | 12 / 19 |
| b=3, a mod 4=2 / otherwise | 16 / 7 |
| odd b, b=a+1 | 8 |
| remaining odd, (a−b+5) mod 4=2 / otherwise | 7 / 11 |
| remaining even, (a−b) mod 4=2 / otherwise | 13 / 20 |

The b=a+3 branch has no live successor. All increments follow by adding the two explicit output coordinates. In particular 3n≤S_final−S_initial for a path of n applications.

The upstream [Cert.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/base/theories/Cert.v) lemma step_bound already establishes |r|≤9(S+40)^2 for each live step, where r is the signed correction in the raw-clock identity. Define P(a,b)=(a+b+40)^3. Put x=S+40≥0, y=S'+40≥x+3. Then
```
y^3-x^3-9x^2
 = (y-x-3)(y^2+xy+x^2) + 3(y-x)(y+2x) ≥ 0.
```
Thus |r|≤P(next)−P(current). Induction using the triangle inequality telescopes this over **every** Reach derivation, irrespective of internal coordinates, path length, recursion depth, or region-checker representation. It proves |R|≤P(end)−P(start), not just a bound on endpoint values assumed to cover intermediates.

## H272 consequence from the halt-only endpoint

The pinned upstream [proof/Final.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/proof/Final.v) theorem orbit is Rch 6 1 A (A+3) with A=1083197534374707740536733690. [HCore.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/theories/HCore.v) defines Rch as ∃n R, Reach ... n R. Use the exact Map.v halts_of_Reach theorem:
```
6 st = 6*35 + 2(A²−36) + R + 6(A²+7A+41).
```
Here st counts ordinary defined transitions only. With C equal to the constant terms on the right, the potential bound yields
```
Rmax = 10167471771750260487752921488116754045645901284707285563141109100543804259147112144
C    = 9386535187803569257444875482802976893430559134390944164
floor((C+Rmax)/6)+2 =
1694578628625043414625486916250548205574911757025360174324014332329060565589676053
 < 2^270.
```
The +2 accounts for the undefined final query and the maximum first-one delay 1 proved in [Agent30's adapter](../agent30-h272-exact-count/H272WeightedLeaf.lean). The bound is deliberately conservative, not the exact score, and is far below the existing champion threshold 2^2600.

## Integration and trust boundary

- `EndpointBound.v` is the proposed Rocq proof of the general cubic potential theorem and bounded halt from Rch, using upstream Map and Cert. It requires no XTop/XFinalProof exact-cost replay and no native computation in the new derivation. It still requires authentic upstream orbit reachability (313 halt-only jobs, reported 275 core-hours). The upstream jobs trust native compilation and Rocq primitive integer/array specifications. No local compilation of this new file: container.exec and Python returned ClientError before execution.
- The actual pinned BusyCoq Individual62.v (blob e92ff912ddf1f2a0e655f30697e2365c4918ef16) uses nearest-first finite lists, with L popping left and pushing written cell right, R vice versa; missing query gives None. TM.v (blob 3c4ad246eec0f834a98f4c592c1401dcdef382fc) defines halts_in as n defined multisteps to a configuration whose query is absent. Its blank c0 uses q0 and S0 on both streams and current cell. TM_from_str assigns rows A0,A1,...,F0,F1. This is precisely the mathematical correspondence in [SourceFiniteSemantics.lean](../agent32-source-queue/SourceFiniteSemantics.lean), identifying A..F with 0..5, S0/S1 with false/true and L/R with false/true. Induct on the exact n transitions: corresponding finite configurations and stream observations agree; the checked Lean finite-to-absolute theorem preserves the final query. This is a written cross-assistant composition, not an automatic transfer of a Rocq proof into Lean.
- `H272BoundedLeaf.lean` is an uncompiled consumer draft accepting ∃k, HaltsAfter h272 k ∧ k+2≤2^270, rather than a supplied exact ordinaryCount. It uses the already accepted h272_cover_iff and halting-time uniqueness. No new axiom is introduced. The bounded premise remains explicit until source proof acceptance.
- Next: compile the small new bound module against pinned upstream base/theories and HCore, compile the Lean consumer against Agent30's accepted source closure, and port only the halting-only checker/certificate interface (or obtain maintainer approval for a clearly disclosed combined cross-assistant trust boundary). Do not independently rerun the 441-core-hour modular exact clock. The actual Raw133 leaf and all sibling obligations must still be handled by the global consumer.

Integer evaluation of the displayed constants used exact JS BigInt. No original-machine kernel proof or global decrement is asserted by this dossier.
