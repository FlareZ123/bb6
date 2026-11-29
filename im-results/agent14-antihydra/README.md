# Antihydra: exact odd-block reduction and Raw8 leaf routing

**Status:** unresolved BB(6) machine. This dossier records exact reductions and routing facts; it does not establish halting or nonhalting and does not determine BB(6).

## Machine and established reductions

The machine is

1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA

The established blank-tape arithmetic model is

\[
a_0=8,\qquad b_0=0,\qquad
a_{n+1}=\lfloor 3a_n/2\rfloor=a_n+\lfloor a_n/2\rfloor,
\]
with credit increasing by 2 on an even state and decreasing by 1 on an odd state. The machine halts exactly when some credit is -1.

Sources already formalize the machine-to-arithmetic bridge; do not rebuild it without finding a defect:

- The [official bbchallenge Antihydra page](https://bbchallenge.org/antihydra), [Busy Beaver Wiki analysis](https://wiki.bbchallenge.org/wiki/Antihydra), and [OEIS A385902](https://oeis.org/A385902) describe the recurrence and balance sequence.
- [rwst/Antihydra-Basics](https://github.com/rwst/Antihydra-Basics) is CC0 and proves the original machine-to-recurrence equivalence, including the Diter floor representation.
- At pinned upstream Cryptids commit c86f15861709b76042998c5211c7b2f83991621b, module BusyBeaver/BB6/M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean formalizes a closed pattern family P(a,b,c) and a Collatz-like acceleration. The start is P(0,3,1); its rules reduce b by 2 while increasing c by 3, then use the b=0,1,2 cases. The theorem CollatzHalts equates machine halting with the accelerated process reaching P(0,2,c). This is a rigorous reduction, not a nonhalting theorem. The README explicitly warns that property tags such as IsClosedPatternSet and HasCollatzReduction do not themselves record a halt/nonhalt verdict.

The [Palomar Antihydra result](https://github.com/ehrlich-b/palomar/tree/main/antihydra) proves that no semilinear/Presburger set containing the initial state is closed under every successful successor. This rules out a common invariant strategy, not nonhalting. The valuation-based block representation below is genuinely non-Presburger and is consistent with that obstruction.

## New exact variable-length odd-block theorem

Write T(x)=x+floor(x/2). Let an odd block start at

\[
x=1+2^V m,\qquad m\text{ odd},
\]
and suppose its odd-run endpoint factors as

\[
1+3^V m=2^k z,\qquad z\text{ odd}.
\]

Then the exact intermediate states are

\[
T^t(x)=1+3^t2^{V-t}m\quad(0\le t\le V),
\]
\[
T^s(1+3^Vm)=3^s2^{k-s}z\quad(0\le s\le k),
\]
so the next odd state is \(x'=3^kz\). The first V transitions are odd and each cost one credit; the next k transitions are even and each add two credits.

For starting credit b, the block-end credit is exactly

\[
b'=b-V+2k.
\]

More strongly, the block is safe if and only if b is at least V. If b<V, the first b+1 odd transitions reach credit -1; if b≥V, every prefix credit in the block is nonnegative. Thus the local block-halting question is completely settled.

This is formalized in OddBlocks.lean, checked with Lean 4.36.0-rc2. The axiom reports for the main block, credit, safety, parity, and seed theorems contain only propext and Quot.sound. The theorem seed_first_odd_block proves the actual initial prefix: (8,0) reaches (27,6) after three even transitions, then the first odd block reaches (135,11) and is safe.

## The remaining global return inequality

For successive odd block starts, write

\[
x_j=1+2^{V_j}m_j,\qquad
1+3^{V_j}m_j=2^{k_j}z_j,\qquad
x_{j+1}=3^{k_j}z_j.
\]

The exact credit recurrence is

\[
b_{j+1}=b_j-V_j+2k_j.
\]

Consequently, nonhalting is equivalent to proving the return condition

\[
b_j-V_j+2k_j\ge V_{j+1}
\]

at every block boundary, starting from (x_0,b_0)=(27,6). This is the new mathematical target. The block theorem removes all uncertainty inside each block; only the next valuation V_{j+1}=v_2(x_{j+1}-1) remains to be controlled.

The reproducible script odd_block_sweep.py checks this candidate inequality over finite prefixes. At 20,000 blocks it reports minimum starting surplus b_j-V_j of 5 (at the initial block), maximum V=20, maximum k=15, mean V=1.993950, mean k=1.999450, and a final state of 46,725 bits. This is computational evidence only, not an all-time proof.

## Exact Raw8 hard-root routing

The literal machine is now included in the reproducible hard-root crosswalk. It is a descendant of retained Raw8 parent (manifest index 4), with six retained A/B-fixing permutation witnesses. The first-use path from blank tape is:

A0@0, B0@1, C1@2, C0@3, D0@4, B1@6, E1@7, E0@11, F1@12, A1@13, D1@19.

F0 is the sole halt slot; the last ordinary row is first queried at time 19. The maximum blank-delay surcharge is exactly 0. The crosswalk script and JSON reproduce this row.

This is a routing result, not a machine verdict or a Raw8 parent cover. The exact weighted leaf obligation at champion score B is

\[
\forall n,\quad \operatorname{HaltsAfter}(\text{Antihydra},n)\Rightarrow n+1\le B,
\]

or alternatively a proof that Antihydra never halts. The accepted-parent membership is supplied by p8_mem in HardRootParents.lean. A formal Antihydra-specific FirstHolePath/cover_iff instantiation in HardRootLeaves.lean remains a useful integration task; the current Antihydra first-use path is independently reproduced by the crosswalk script.

## Next research actions

1. Prove or refute the return inequality b_j-V_j+2k_j≥V_{j+1}; use the exact odd-block recurrence rather than enlarging finite congruence moduli.
2. Relate the odd-block variables (V_j,k_j,b_j) to the upstream Collatz-like P(a,b,c) acceleration; seek a non-Presburger invariant or a sharper return map.
3. Add the formal Antihydra FirstHolePath and weighted leaf theorem to HardRootLeaves.lean, then integrate its exact obligation into the Raw8 parent cover.
4. Keep finite sweeps and exploratory models in im-results/. No Antihydra halting verdict or BB(6) upper bound is currently established.
