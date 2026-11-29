# Raw139 F0=1RE, B1=0RD: growing two-phase binary counter

Exact partial table: `1RB---_1RC0RD_1LD0RF_1RA0LE_0LD1RC_1RE0RE`, codes `[7,24,11,13,14,21,3,16,12,11,19,17]`. This is the missing premise in Agent48's `cover_oneRE_of_RD`, not a global Canonical37 closure.

**Proof.** Use the head-first zipper of `SweepPumping`, with the scanned bit in the left list and implicit blank padding. Let Z=001, O=111, P=001101111111, Q=110111, X=1000100100100100111. At time 12429 the partial machine reaches the family configuration C(6), where C(k) has state D, left P Z^k Q and right 0110 0^(k-6) X. The arbitrary-width induction proves that for any n>=1 and any right tail R, D with left P Z^n Q and right 0110 R reaches D with left P Z^(n+1) Q and right 0110 0 R in a strictly positive number of steps.

The proof uses two counter phases, each sweeping over least-significant-first three-bit digits. Fixed transition identities hold for arbitrary untouched tails. The dMicro and fMicro lemmas transport arbitrary runs of O digits; carry resets low digits to Z and changes the first Z to O. Phase A counts to all ones, overflows to phase B with all zeros at the same width; phase B counts to all ones, overflows to phase C at width one larger. Structural induction on digit count proves entire counter cycles without enumerating exponentially many transitions. The initial 12429-step witness uses kernel reduction. The growth lemma supplies arbitrarily long execution of every completion, since no transition on A1 is defined in the partial table.

`OneRECounter.lean` contains the proof. `OneREParent.lean` discharges the exact outstanding child of the previously audited conditional cover, obtaining `Cover (WeightedBound B) (BB6.Agent6F0.parent ⟨true,true,4⟩)` for B >= 12488. Thus the new child represents 25 nonhalting completions, and the parent spans 625 completions, including the already covered siblings. The F0=0RC/A1=0RD child is distinct and remains open.

**Status:** local Lean 4.36.0-rc2 checked the core seed, arbitrary-width advance and growth against copied exact zipper, transition and pumping definitions, with axioms propext and Quot.sound only. The original-source bridge and parent closure have been committed and dispatched to CI at b729a9ad548a7f53afcadd9a872b64a4415f7af6; do not treat them as source-audited until the run succeeds.

## Exact return times

`OneREExactTime.lean` strengthens the arbitrary-width growth to a specified step count. If the counter width is k>=1, the C-to-C transition takes exactly 190*2^k+35 steps. The two counter costs are A(k)=98*2^k-12*k-96 and B(k)=92*2^k-12*k-92; the linear carry/overflow terms cancel in the complete cycle. Summing the geometric series gives
`run0 ctr (12160*2^n+269+35*n) ⟨0,[],[]⟩ = some (family n)`
for every natural n. The local kernel check of `advance_exact` and `family_exact` reports only propext and Quot.sound.

`OneRENormalized.lean` provides exact table transport and the prospective reduction from 48 to 47 normalized obligations after the already accepted nineteen parents (independent of E0=0LF). The original-source parent audit is [run 46264291815](https://github.com/FlareZ123/bb6/actions/runs/46264291815); the expanded source audit including the exact time and normalized graft is [run 46265194917](https://github.com/FlareZ123/bb6/actions/runs/46265194917). Both remain queued at 13:00Z. The normalized count and parent composition are pending original-source acceptance, not declared closed in the global roster.

The adjacent F0=0RC/A1=0RD family has an exact six-bit queue-scan lemma and a synthetic counterexample to an overly broad candidate invariant, preserved in `../agent14-f0-zeroRC/ZeroRCScan.lean`. The latter is not a reachable configuration or evidence of halting from blank.
