# G16 exact silent-block arithmetic

**Status:** paper proof for arbitrary finite and periodic incoming signal words, with eight Lean-accepted theorems against Agent27's arithmetic model (run [46329268684](https://github.com/FlareZ123/bb6/actions/runs/46329268684), compiled artifact 15336699054; and run [46330144881](https://github.com/FlareZ123/bb6/actions/runs/46330144881), compiled artifact 15336964471; only Quot.sound and propext). No root hit/nonhalt verdict and no raw-TM transport claimed.

The pinned upstream [G16 reduction](https://github.com/Yeyito777/bbchallenge-discoveries/tree/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16) reduces 16 live literal machines to the same top-event question. This work builds on [Agent27's sparse words and modulus-five quotient](../agent27-g16-carry-stream/README.md), not a competing replay of the frontier.

## Exact certificate for any silent output block

Use the ordinary state x≥2, input signals quiet, add(a), carry(c), where c is the preceding half-r value (the signed-offset implementation uses c−2). At a carry the odd branch, and only that branch, emits a passive addition rather than a carry. On the odd branch

    2 x' = x + c + 7.

A passive addition has x'=x+a and emits quiet. Build a pair (D,B) for an incoming word W as follows, reading from its start and maintaining D=1,B=0:

- quiet: no change;
- add(a): B←B+D a;
- carry(c): B←B+D(c+7), D←2D.

Thus D=2^A where A is the number of incoming carries. The summary of concatenation UV is (D_U D_V, B_U+D_U B_V). It is independent of initial x.

**Theorem:** the whole output word is carry-free iff D divides x+B. In that case its final state is exactly (x+B)/D.

Proof: if all carry branches are odd the affine identity holds by induction. Conversely, divisibility by the full D forces divisibility by each prefix D_p because all later terms of B are multiples of D_p. At the next carry, the numerator x_current+c+7 is even iff x_current+c−2 is odd. Hence the needed branch is the real odd branch, and induction recovers the genuine state and every branch. The x≥2 domain is preserved by all ordinary updates.

If A>0 and x+B is not divisible by 2^A, the first outgoing carry is precisely at incoming carry number 1+v2(x+B), since a prefix with j carries is silent iff 2^j divides x+B. This turns an all-odd prefix search into a divisibility test. Its time is the selected incoming carry's timestamp; trailing and leading quiet/add signals do not introduce an outgoing carry.

In the signed-offset convention v=c−2, an odd carry emits x'−3, and total emitted passive amount on a silent block is

    S_in + 6A + x_initial − x_final,

where S_in is the sum of input add(a) amounts and carry offsets v. This follows from x'+out=x+v+6 on odd carries and x'=x+a on adds. It gives an exact aggregate for skipping the block without replaying its passive events.

## Periodic driving: exact number of wholly silent periods

Let W repeat from a known boundary with A>0 and D=2^A. Put T=(D−1)x−B (signed integer). If W is silent once, T transforms to T/D. For n repetitions the candidate final state is x_n=(x+B(1+D+…+D^(n−1)))/D^n. Since D−1 is invertible modulo D^n, the concatenation criterion gives

    n complete silent periods ⇔ D^n divides T.

Thus T=0 is an exact permanent silent trap, and otherwise the maximal number of complete silent periods is floor(v2(|T|)/A). If this number is n, use the corresponding state x_n and the preceding first-carry rule on one period. No search for repeated boundary states is necessary. This is more general than characterizing a trap only at an already observed fixed state: it gives the exact delay before the first outgoing carry from an arbitrary valid birth state. For A=0 the output is automatically quiet regardless of state.

The Lean source [OddAffine.lean](OddAffine.lean) proves the arbitrary-word divisibility equivalence, fixed silent state equation, and periodic replay corollary in Lean 4.36.0-rc2. [OddRepeat.lean](OddRepeat.lean) extends this to the exact finite-period divisibility condition; its three printed certificate theorems passed the exact source-closure audit in run 46330144881. The valuation and finite-delay formulas above are paper derivations; they do not establish that any authentic G16 level is trapped.

## Exact residue-return parity stream (complementary to Agent27)

Agent27's quotient map on a residue-return word is q' = ceil((q+B_q)/D). For n repetitions, let E_j∈[0,D−1] encode the odd branch bits of repetition j, least significant bit first. Then

    D^n q_n = q_0 + B_q (1+D+…+D^(n−1)) + Σ_{j<n} D^j E_j.
    Σ_{j<n} D^j E_j ≡ B_q/(D−1) − q_0 (mod D^n).

The complete binary branch stream of this repeated residue-return word is therefore the 2-adic expansion of the displayed rational. This yields an exact random-access parity-block formula (modular inverses of D−1), with no intermediate quotient replay. The signed B_q here is Agent27's quotient offset, not the positive B of the silent-word theorem. An algorithmic use is to compute fixed-point parity and transient bits from one affine summary; producing the outgoing signal amounts still requires recovering the relevant states.

## Exact finite-state coupling and shared suffixes

Let two ordinary initial states be x and x+5 (x≥2). Quiet/add preserve their gap. At an incoming carry, if the lower state has even branch, the lower emits a carry, the upper emits an addition, and the state gap remains 5. If the lower has odd branch, the upper emits a carry and the updated states become identical. Determinism preserves equality thereafter. Thus the final gap is 5 iff the entire upper output is carry-free, and 0 otherwise. In particular, the first upper outgoing carry is an exact synchronization boundary; from there the two output streams share the entire suffix. This is an explicit finite-word coupling, not merely the eventual fixed-state result.

For general x≤y with x≡y mod5, let h=(y−x)/5 and h' be the analogous gap after a carry. The carry identity 2x'=x+c+2+5e and equal-residue monotonicity imply 2(h'−1)_+ ≤ (h−1)_+, where the plus denotes truncation at zero. Noncarrying steps preserve h. Across A incoming carries,

    2^A (h_final−1)_+ ≤ (h_initial−1)_+.

Consequently any starting interval of a single residue with width ≤5·2^A has an image of at most two adjacent states in that residue's image class. The five residue images together contain at most ten states. This provides exact bounded-state summaries of long words and a mechanism for sharing suffixes of adjacent-state transductions. Computing the first upper carry via the odd-affine summary avoids searching for the synchronization point. Distinct residues need not merge; this is not an argument that arbitrary deep stream periods have small descriptions.

[Coupling.lean](Coupling.lean) formalizes the adjacent dichotomy, suffix sharing, exponential gap bound, and at-most-two image theorem; exact source check pending.

## Computation and direction

An independent JS active-event-only packed cycle implementation reproduced the existing first 43 top events, with 36,302,851 ordinary carry transformations and 7,145,410 stored active records. The 43rd event is t=5694627707692056915649557647, P=24196083061985739040474339026. Eager full-period DAG compression was worse (14.7 million allocated nodes by event 20); do not repeat that experiment. This is not a new finite frontier: Agent27's native workflow [46328114913](https://github.com/FlareZ123/bb6/actions/runs/46328114913) already reached event 51 and a longer nonhit horizon. The next worthwhile use of the present theorem is symbolic silent-run skipping and exact permanent-trap recognition at newly inserted levels, not another independent long scan.
