# F344: exact ternary frontier controller and remaining suffix-return problem

## Statement and status

For the literal one-hole table `1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF`, use the corrected Agent50 block convention: 4-bit blocks ordered physical right to left, offset 0 the rightmost (MSB) cell. Let a frontier configuration be B0 on the first block of `6^n S`, with all cells to its right blank and the first bit of S zero. Define the **suffix operation** G(S) to be the exact partial-machine execution from D0 on S, stopping at its first exit into the immediately rightward block. It is successful if it makes a finite nonhalting execution returning F3, with its updated S first bit still zero. The suffix can be semi-infinite with finite support; no fixed length or fixed skeleton is assumed.

**Conditional exact macro (paper proof below).** For n≥2, if the first 3^(n−1) successive G operations succeed, the frontier advances by four cells to B0 on `6^(n+1) G^(3^(n−1))(S)`, with blank tape to its right. The number of primitive transitions is exactly

    69*3^(n−2) + 2 + sum(cost(G_j), j=0..3^(n−1)-1).

For n=1 the corresponding count is 25+cost(G(S)). Thus an all-time suffix-return invariant suffices to decide F344 from an authentic reachable frontier. This is an exact conditional algebraic decomposition of the machine, not an unconditional nonhalting result. The starting frontier snapshots are empirical, and this paper proof is not yet Lean-kernel accepted.

## Finite block identities and inductive proof

Write b Q0 or b Q3 for entering block b from the physical right or left respectively; arrows give modified block, outgoing control, direction (L = increasing block index), and primitive cost. These are direct finite evaluations of the literal transition table:

    6 B0 -> C A L 6       2 C0 -> C A L 4
    6 D0 -> 9 D L 4       9 F3 -> C A L 13
    C B3 -> C A L 1       C C3 -> D D L 1
    D F3 -> 2 B R 4       D B3 -> C C L 1
    9 B3 -> 8 C L 1       8 B3 -> 8 A L 1
    8 C3 -> 9 D L 1       2 D0 -> 6 F R 3
    6 A0 -> E B R 1       E A0 -> 6 C R 1
    2 A0 -> A B R 1       A A0 -> 2 C R 1

The letter A as a block is hex 10; the letter A as a control is the TM state. Internal A0 pairs toggle a bit twice and restore the block; at S they likewise cost two steps and return B3 then C3, because S has zero first bit before each pair. External D0 requests are answered by successful G, returning F3 with zero first bit.

Define three subroutines on k consecutive prefix blocks, returning to the physical right in state B3 with output `2 6^(k−1)`:
- P_k starts with B0 on `6^k`.
- Q_k starts with D0 on `6^k`.
- R_k starts with C0 on `2 6^(k−1)`.

Use request words over D and A (external suffix entries). A's always occur in adjacent pairs. At k=1, the identities give P and R request word AAD, Q request word DAAD. Their **internal** costs p1=12, q1=23, r1=10 omit all external suffix operations.

For k≥2, split off the first block. The B-entry P_k first changes it to C and issues A to the tail; the tail's leading 6 toggles to E and back, answering B then C. The first block becomes D and invokes Q_(k−1). Its B return changes the first block D to C and invokes R_(k−1) on the updated tail. On its B return, a second A pair toggles the tail's leading 2 to A and back. The first block becomes D, invokes the tail's leading 2 with D0 (restoring 6 and returning F), then D F3 returns as 2 B. The two recursive calls are the only external suffix requests. The intervening internal costs sum to 23. R_k has the identical execution after its first entry, which is two steps cheaper. Consequently

    W(P_k)=W(R_k)=W(Q_(k−1)) W(R_(k−1)),
    p_k=q_(k−1)+r_(k−1)+23, r_k=p_k−2.

For Q_k the leading 6 becomes 9 and invokes Q_(k−1). Its B return changes 9 to 8 and invokes R_(k−1). The tail now starts with 2, so the A pair restores it and 2 D0 restores 6; the leading 8 becomes 9 before the F return. The rule 9 F3 -> C A L 13 then joins the initial post-entry state of P_k (which cost 6). The extra cost outside the two recursive calls and P_k is 4+1+8+(13−6)=20. Hence

    W(Q_k)=W(Q_(k−1)) W(R_(k−1)) W(P_k)=W(P_k)^2,
    q_k=q_(k−1)+r_(k−1)+p_k+20=2*p_k−3.

Induction gives W(P_k)=(DAADAAD)^(3^(k−2)) for k≥2, containing 3^(k−1) D calls and 4*3^(k−2) A calls. The internal cost is p2=56 and p_k=3*p_(k−1)+18 for k≥3, so p_k=65*3^(k−2)−9. After P_n, the block immediately to its right is blank. An exact 11-step two-block execution starting at that blank's B3 restores the old leading 2 to 6, writes 6 in the new block, and reaches its B0 with no visits beyond either block. Adding 11 and the external A-call cost proves the displayed frontier formula. The conditional hypothesis is used only for D requests; paired A requests leave the suffix unchanged.

## Consequence and decisive next step

The exponentially growing prefix can be discarded in the long-term analysis. Starting at n=10, for example, its successive epochs sample the *same* suffix orbit at cumulative indices 3^9*(3^m−1)/2 after m epochs. A proof of successful G for that orbit (or of an invariant containing it) closes the frontier induction; no simulation of the exponentially long prefix is necessary. G is not merely a fixed permutation of the observed 50-bit canonical vector: intermediate suffix words can leave that skeleton.

A direct block-suffix computation from the saved n=10 word shows G alternates short 3-step leading-X=1 updates with longer leading-X=5 excursions initially. At zero-based G call 3267, the output changes skeleton position 72 from fixed 9 to 8, a concrete counterexample to invariance of Agent50's five-snapshot fixed-position mask under each individual suffix call. This does not contradict its sampled frontier structure. See the independent executable `ternary_controller.py` in this directory for the block rules, request-word/cost tests, and reproduction of the counterexample.

Do not treat the conditional theorem as a Raw0 Cover, source-accepted proof, or global Canonical decrement. Needed: (1) authentic entry proof to a suitable frontier, (2) all-time G-return/first-bit-zero invariant, (3) source bridge and Lean proof. The first two are the mathematical focus; the 50-bit skeleton alone is insufficient.
