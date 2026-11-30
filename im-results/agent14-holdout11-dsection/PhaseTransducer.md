# Complete alternating-phase rational relations for H011

**Status:** exact mathematical reduction from the original-source D0Step calculus, corroborated by primitive simulation. Not yet a Lean formalization of the transducers or an all-time decision. Unlike the restricted marker-five relation, these relations include every valid pair of stacks, including every nonempty-left section and arbitrary restart depth. This is a different route to the seed invariant, not a refinement of the earlier cap-parser underapproximation.

## Phase decomposition and termination

Encode a D0 configuration by L#R, where L is the binary left stack written farthest-first and R is the right stack written nearest-first; the scanned zero is represented by #. Outer zeros are immaterial. Let a right phase start with r odd (or terminate immediately when r is even). Apply the right-side D0Step rules until r is even or the hazard occurs. A successful right macro strictly decreases r: the outputs are r/8, r/4, r/32, or 16*(r/32)+15 on r=32b+19. Thus every right phase terminates.

An even-right valid section has l mod 4=3 by D0Step.valid. Apply the odd/even/back constructors on the left until r becomes odd. The first two replace l=pre(2m+3)(2a) or pre(2m+4)(2a) by 4a+3 or 8a+7 respectively, strictly decreasing l. Back changes r to pre(5+h)b, which is odd, and ends the phase. No hazard occurs in an even-left phase. D0Step.total and validity ensure no other case is missing. Hence each alternating pair is finite, with positive primitive clock on every genuine odd-start round.

## Exact rational transducers

The right phase copies L, consumes #, then applies the following nearest-first prefix rules. Each successful consumed prefix produces the listed *farthest-first* appendage to the left stack.

| Input prefix | Append to left | Virtual right prefix |
|---|---|---|
| 111 | 011 | empty |
| 10 | 11 | empty |
| 11000 | 00111 | empty |
| 11001 | 0 | 1111 |
| 1101 | halt | none |
| 0 | stop, output #0 and copy remaining right tail | none |

The virtual prefix is consumed before actual input; its only possible values are empty, 1 and 1111. The five-state transducer in phase_transducer.py therefore implements every right phase, and a separate five-state recognizer accepts precisely the right-phase halting inputs. In particular the first-scan hazard has the explicit regular expression (111* here means repetitions of the three-bit word, not the final bit):
```
[01]*#((111)*10|(111)*1100|(111)*11000)*(111)*1101[01]*
```
Each two-zero merge adds three ones to the following run, leaving its length modulo three unchanged. A one-gap 1 mod 3 run or a three-gap 2 mod 3 run advances without adding ones; all other gap/residue pairs stop or halt. The regex is a direct exact characterization independent of the left stack.

For the left phase reverse the whole input word. Copy the farthest-first right stack except its final zero, and consume #. For each left restoration branch the actual input is nearest-first. Consume a left run of 2m+3 or 2m+4 ones and a zero, emitting 11 followed by 2m zeros. Feed back virtual prefix 11 or 111 respectively. This output deliberately withholds the last zero of the new right stack: the next even-phase macro consumes that zero. Indeed the actual new right stack is 2*(4^m*(4b+3)), whose reversed bits are reverse(b),11,0^(2m+1). The final back branch consumes 110 1^h 0, emits 1^(h+5)#, and copies the untouched left suffix. This follows directly from l=pre 2 (2*pre h (2a)) and r'=pre(5+h)b. The virtual left prefix is empty, 11 or 111, and parity/termination checks are finite-state. Reversing labels and edges of this 13-state graph restores the common L#R orientation.

All rules are exact translations of the seven constructors in D0Decision.lean and the hazard in D0Return.lean. The proof of completeness is by induction on phase macro length and the buffer invariants just described; each edge path corresponds to legal input prefixes, and each valid macro run supplies such a path. Four explicit zero pads on each side suffice for individual phase evaluation: after the last physical bit a right phase needs at most three zeros for gap plus one for stopping; a left phase may finish an odd/even run, then consume a virtual 111 with one zero and a final back with two zeros. For language operations we instead saturate under all outer zero insertions/deletions, so no representative or blank-boundary dependence remains.

## Exact backward recurrence

Let H be the right-phase halting language, R the normal right-phase relation and L the left restoration relation. On valid D0 configurations define U0=H and U_(i+1)=H union Pre_R(Pre_L(U_i)). Each U_i is exactly the configurations halting within at most i completed right-left rounds and the next right phase (an initially even stack has an empty first right phase). This follows by induction from totality of the phase decomposition. Their union is the full halting basin. A fixed point U_i=U_(i+1), with the authentic seed #1111111 absent, would prove H011 nonhalting via avoid_d0_hazard_iff, since the blank execution reaches that seed at primitive time 23. Equivalently, a padding-saturated regular language containing the seed and closed under R;L, disjoint from H, is an all-time certificate.

The checker computes exact preimages by the finite product of a rational transducer with a target DFA, determinizes the input NFA, and saturates by the two outer-zero quotients followed by outer-zero closure. This is sound and complete on numeric tape equivalence classes: the target is already saturated, and every numeric phase has a sufficiently padded raw path. No finite-width cutoffs are used in accepted language results.

## Reproduction and evidence boundary

Run python phase_transducer.py --samples 5000 --depth 3. The local standard-library run checks 5,320 inputs, including all valid pairs l<16,r<32, and 5,000 seed-12345 random pairs up to 99 bits. It compares the entire endpoint or exact halt-query count with an independently implemented primitive table, and compares the full transducer output set to the exact arithmetic phase. Counts: 2,146 normal right phases, 575 right-phase halts, 2,599 left phases. The minimized H DFA has 8 states. Exact minimized U_i counts:

| i | DFA states | authentic seed in U_i |
|---:|---:|---|
| 0 | 8 | no |
| 1 | 358 | no |
| 2 | 3,581 | no |
| 3 | 33,837 | no |

Depth four exceeds the explicit 200,000-subset cap; this is not a proof of stabilization, unbounded safety, or nonregularity. The source blob is 3d50fc4524968344b782c39ff847c97e7723742a (byte-identical to the executed local file).

Next: use the complete relation to search for a seed-specific regular inductive separator without materializing the rapidly growing exact backward DFAs; exploit its very small control graphs, alternating scan orientations, and padding saturation. Prior partial marker-five automata are useful for candidate construction but not required by this complete relation. The present mathematical derivation has not been exported as a new Lean proof term; source-level D0Step soundness and totality are already verified. No new BB(6) upper bound or H011 decision is claimed.
