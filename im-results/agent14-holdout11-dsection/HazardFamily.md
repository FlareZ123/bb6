# A parametric H011 hazard cone with an exact affine clock

This is a prepared-state theorem, not a blank-origin decision. It explains the local failure in the sharp four-aligned obstruction and identifies an entire regular language of unsafe marker-five data.

Use nearest-first word concatenation and the abbreviations

| Symbol | Word |
|---|---|
| B | 1^8 00 |
| A | 1^4 00 |
| C | 1^12 00 |
| E | 1^20 00 |
| D | 1^6 00 |
| G | 1^4 0 |
| X | 1^8 0000 |
| Y | 1^8 0 |

For a,b nonnegative integers and any finite binary tail t beginning in 1, let the initial marker-five data be

w = B^a E B^b D A G t.

The following two complete marker-five returns are exact:

w → B^(a+1) A A B^b X Y t → B^(a+1) C B^b X Y t,

with primitive costs 372+106(a+b) and 232+106a, respectively. From the last word the machine halts on query 198+30(a+b), before another complete return. Therefore the exact number of queries from the prepared state is

**802 + 242a + 136b**, including the undefined C1 query (one fewer successful primitive transition).

## Derivation from the existing cap and scan lemmas

Let F=1111, S=111100, K=00001111, and write a word also for its low-end prefix operator on natural numbers. The augmented-normal cap on D A G t uses plainFour 0 (G t) at cost 15, then augZeroNormal 0 at extra cost 99. Its cap output is F K G t. The top normal return prepends F, so F F K G t = X Y t. This is an equality of prefix operators for every tail, not just a checked numeral.

A leading B contributes 106 to the cap clock and maps a normal return output v to Bv, by augTwoNormal 1 (or eightCarryOut and emptyLeftEightLift). A leading E contributes 34*3+72=174 to the cap clock; its normal output transformation on v is B A A v, by augTwoNormal 3 and the identity F S^3 F x = B A A F x. The initial marker-five merge, final frame pop and return sweep contribute 84 to the augmented-normal cap clock (certifiedFive). Hence the first stated clock is
15+99+106b+174+106a+84=372+106(a+b).

For the second return, resolve the first A by augFour 0, cost 42: the paired return prepends eight ones to the second A, producing C. The B^(a+1) prefix is stable at cost 106(a+1). Total 42+84+106(a+1)=232+106a.

For the third attempted return, all left frames can be arbitrary, so no restoration is needed before the hazard. The exact prefix scans are as follows.

1. The marker-five merge (mergeRun 0, cost 16) enters augmented mode on B^(a+1) C B^b X Y t.
2. Each of the a+1 B blocks (mergeRun 1, cost 30 each) enters augmented mode on the next positive suffix.
3. C in augmented mode is a fifteen-one run with a two-zero gap; zeroScan 1 consumes it in 71 steps and enters plain mode on B^b X Y t.
4. If b=0, X is an eight-one/four-gap plain scan. gapAugment 1 consumes it in 55 steps and enters augmented mode on Y t. If b>0, the first B uses evenMerge 0 in 23 steps, the remaining b-1 B's use mergeRun 1 in 30(b-1) steps, and X now uses gapAugment 2 in 62 steps. The cost in either case is 55+30b.
5. Y in augmented mode is eleven ones followed by one zero and a positive tail. triplePump 3 consumes the first nine ones in 21 steps, leaving the two-one/one-zero/one prefix. Its numeric stack is congruent to 11 modulo 16. d0Hazard then executes four defined transitions followed by the undefined C1 query, cost 5.

The third cost is therefore 16+30(a+1)+71+55+30b+21+5 = 198+30(a+b). All prefix steps are source-proved successful exact runs; the final four steps and undefined fifth are explicit in dHazard. This proves both halting and the exact clock for all parameters.

Source lemmas: [D0CapGrammar.lean](D0CapGrammar.lean) (plainFour, augZeroNormal, augTwoNormal, augFour, gapAugment); [D0StableEight.lean](D0StableEight.lean) (eightCarryOut, emptyLeftEightLift); [D0CertifiedParser.lean](D0CertifiedParser.lean) (paired normal return); [D0Carry.lean](D0Carry.lean) (mergeRun); [D0ZeroTwo.lean](D0ZeroTwo.lean) (zeroScan, evenMerge); [D0Block.lean](D0Block.lean) (triplePump); [D0Return.lean](D0Return.lean) and [Holdout11.lean](Holdout11.lean) (d0Hazard/dHazard).

## Connection to the exact ordinary-word obstruction

The witness in [ordinary_certificate.js](ordinary_certificate.js), after 18 marker returns, has precisely this form with a=4, b=2 and t=1111. Its remaining 2042 queries agree with the symbolic formula.

Furthermore, this is not just a single ordinary-word exception: the primitive trace of the initial witness has head displacements confined to [-43,73] through the halt, while the final initial one is at position 71 (initial head at position 0). Thus the first 73 cells on the right, including the two blank cells after the final four-one run, are all that matter. Replacing the tape at positions >=74 by any finite binary suffix leaves every transition of the entire 11096-step successful trace and the final halt query unchanged, by induction on the primitive local transition rule. In data-word notation, every word beginning with

1^20 00 1^8 00 1^12 00 1^12 00 1^4 00

and followed by any tail has the same prepared halt query 11097. Taking a canonical tail in the ordinary language O supplies an infinite regular family of four-aligned two-gap words that achieve the sharp twenty-return horizon. The head-bound certificate is part of the independent primitive checker.

This sharpens the required invariant: no predicate that contains an entire ordinary-word cylinder of this form can establish all-time nonhalting. The actual seed has not been shown to reach any member of the hazard cone.

The symbolic derivation above has not yet been transcribed into a kernel-checked Lean theorem in this incarnation; [hazard_family.js](hazard_family.js) independently checks the exact two return words, two clocks and halt formula for 180 diverse parameter choices. Those checks corroborate the derivation but are not its proof.

## Two more direct parametric hazard cones

For every a,b,m ≥ 0 and every positive tail t, let H_m = 1^(6m+2) 0. The following marker-five words halt exactly at the given primitive query, counting the undefined last query:

| Input | Exact halt query |
|---|---|
| B^a H_m t | 28 + 30a + 14m |
| B^a C B^b X H_m t | 154 + 30(a+b) + 14m |

Proof: after the initial merge (16 steps), scan a stable B blocks (30a). In the first case the remaining H_m t is in augmented mode. Its run length is 6m+5 after the three carried ones. triplePump with 2m+1 consumes 6m+3 ones, costs 14m+7, and leaves the two-one/one-zero/one hazard. d0Hazard costs 5 queries. In the second case C first consumes 71 steps and enters plain mode. The B^b X sequence costs 55+30b and enters augmented mode, exactly as in the third attempted return above. Apply the same triplePump and hazard argument. These uniform equations are derived from the same source-proved lemmas; no assumption on subsequent tail bits beyond its initial one is necessary.

Independent primitive simulation checked 480 parameter/tail combinations for the two formulas. These cones can seed exact backward reachability independently of the earlier two-return family. For the sharp ordinary cylinder, the simulator additionally verifies that every state-D empty-left configuration has head position ≤1, so all marker tests inspect cells within the preserved region; the arbitrary-tail extension cannot introduce extra marker returns.

## Exact finite-depth ordinary intersection

For every i=1,...,6, the computed sufficient-halting language U_i intersects O in exactly two cylinders: the words beginning E B C C 1111 or A C B C C 1111, followed either by the end of the word or two zeros and an arbitrary ordinary tail. Both inclusions are checked by DFA counterexample search in hazard_backward.js. The second cylinder is the one-return predecessor of the first and has exact halt query11223. No other ordinary words enter this particular six-level backward analysis; this is not a statement of global exhaustion of ordinary halting words.
