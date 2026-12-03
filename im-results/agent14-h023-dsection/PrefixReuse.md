# H023: recursive prefix reuse and arbitrary-tail arithmetic

**Status:** exact source-rule-derived paper argument and executable arithmetic, no new kernel-accepted theorem or machine decision. The [periodic safety obstruction](../../results/2026-12-03-h023-periodic-safety-obstruction.md) is a separate infinite-family theorem with an independent finite primitive certificate. The engine below is an efficient route toward a decisive blank-origin result.

## Arbitrary-tail recurrences

The [arithmetic evaluator](arithmetic_return.js) composes the checked local rules from H023.lean and Double.lean without inspecting cells outside explicitly displayed prefixes. As in CounterReturn.md, U(p,m)=(10)^p 1^m, A(j)=(10)^j1. All tails are arbitrary, with finite support only needed for the evaluator's representation.

- D(00 L,0,U(p,m)), m>=3, maps to D(L,0,U(p+2,m-2)) in 6p+10 moves (triple and d11). Repeating h times gives cost 6h^2+(6p+4)h. This consumes a left zero buffer directly.
- D(A(j+2)0 T,0,U(p,m)), m>=3, maps to D(A(j)0 T,0,U(p+3,m-2)) in 6p+18. It is the same proof of counter_step with tail T substituted throughout. Repeating h times costs 9h^2+(6p+9)h. Counter reset (m=1) and the two boundary cases likewise preserve the arbitrary tail after consuming the displayed A(j)0. For odd m=2r+1, a full reset sends (j,p,r) to (j-2r-1,1,p+3r+1) with clock 9r^2+(6p+9)r+4(p+3r)+12. The terminating arithmetic drain uses logarithmically many full resets, with exact finite boundary cases; for even m>=4 it batches ordinary rounds until m=2 or j<2.
- D(L,0,U(p,2)), p>=1, reaches D(A(p-1)L,0,U(1,5)) in 2p+25. The double_entry proof uses only the displayed (01) pairs, never reads the tail.
- D(L,0,U(p,1)) reaches E(L,1^(2p+4)) in 4p+7 by single_tail; the E sweep/exit then uses the original exact local rules.
- For D(0^7 L,0,00 U(q,m)), the root_zero/root_consume proofs with a zero prefix give D(L,0,(10)^3 110 U(q,m)) in 23 moves. Two-pair transfer and the even/odd internal-transfer rules preserve L. At q even, E(0^(m-1)(01)^(q+4)L,1^6) is reached in 49+7q+3m. At q odd the D1 section has left prefix (01)^(q+5) and right unary length m-1; if m=1, double_entry applies directly.
- D(L,1,(01)^(2h)R) maps to D((01)^(2h)L,1,R) in 14h. This is transfer_two iterated with arbitrary L; it does not require the rest of the right ray to be unary.

All of these statements follow by composing the indicated already checked source equalities for arbitrary streams (the expanded-tail forms are not separately kernel-checked). The executable uses exact BigInt clocks and canonical edge-run stacks. A prepared-input primitive comparison exercised 2160 configurations across the nine original branches, and a further 576 cases exercised the generalized alternating transfer. The major performance bottleneck remaining after edge-run/affine acceleration is thereby removed.

## Prefix reuse lemma

Let S=D(blank,0,U(1,8)), the authentic step-18 state. For a finite successful primitive prefix from S to some D(blank,0,w), let d be its signed final head displacement in the reflected orientation and N a nonnegative bound on the number of initial left cells read during the path. Then for every stream T and z>=N the same primitive path gives

D(0^z T,0,U(1,8)) -> D(0^(z+d) T,0,w),

with identical duration. It is simply the deterministic tape locality lemma; no approximation of a repeated trajectory is involved.

The program tracks a slightly different but equally valid sufficient envelope directly from arbitrary-tail macro identities. For each macro, a left drop by k consumes k explicitly displayed cells; a left prepend adds k displayed cells. Track cumulative net displacement d, initially zero, and N=max(0, -d at every intermediate drop). For every successful macro the only left-tail bits its proof inspects are among explicitly consumed cells. In the high-level rules above this follows from their displayed arbitrary-tail statements; for the base rules d01/d10/sweepRight no left bits are read, d11 consumes two, sweepLeft consumes its indicated pairs, and the E branch consumes pairs then one or five cells as appropriate. For e1 the replacement of its first cell is represented as a drop and prepend. In the composite rules each consumption precedes the corresponding insertion; the exact arbitrary-tail equations can also perform intermediate sweeps over newly inserted prefixes without increasing required initial depth. A fixed-length sweep remains valid even when a transplanted tail would permit a longer *maximal* sweep.

Inductively an arbitrary tail T starts beyond offset z+d and the two computations agree on the prefix up to that boundary; every recorded consumption is permitted when z>=N. At a blank-left checkpoint the residual prefix is all zeros. Thus the tracked envelope suffices for the displayed transplant statement even without materializing the primitive path. A reused prefix with envelope N' and displacement d' at current displacement d updates N to max(N,N'-d) and d to d+d'. The cache consists only of **earlier actual successful prefixes**, so this is an ordinary induction on the sequence of accepted macros, not a circular proof or presumed infinite execution.

When E(0^z(01)^k,1^6) has z>=5, e000 enters S with a left zero buffer of length z-5 before the pair tail. It can reuse any earlier S prefix whose envelope fits this buffer. The implementation uses binary search for the latest fitting blank-left Good checkpoint. Since the trace itself generates these earlier prefixes, it accelerates its nested subcomputations recursively without an external table. The code [prefix_return.js](prefix_return.js) is deterministic and can resume from its own checkpoint state.

## Evidence and computational scale

The direct primitive transplant test checks 180 distinct finite contexts against the literal runner. Four substantial E gates agree in exact endpoint and clock with the arbitrary-tail evaluator:

| E(z,k) | Exact result | Primitive count | Arithmetic iterations | Prefix reuse iterations |
|---|---|---:|---:|---:|
| (714,1116) | halt query | 715682 | 55 | 2 |
| (22454,25368) | U(20950,32068) | 2475453521 | 439 | 24 |
| (2570397390,27525463524) | U(26092765099,5435869261) | 102380603915650714239 | 39392 | 47 |
| (119289355497398,26957098848552) | U(73123228400471,26957097621024) | 12283646235462048968500823198 | 643438 | 4 |

The earlier distinguished counter trace is reproduced; the arithmetic-only extension reached C(100080326021492) at clock 42965026206632723250783491732. With prefix reuse, 20000 physical evaluator iterations from step 18 reach more than 10^348 successful primitive moves, with 8119 earlier Good checkpoints and 1209 exact reuses. The exact endpoint and count are reproducible by `node prefix_return.js prefix 20000`. This is a massive finite successful path, not evidence that the actual machine cannot halt, and not a lower bound for BB(6) unless the machine eventually halts.

Run `node arithmetic_return.js check`, `node prefix_return.js check`, or the prefix command above from this directory. The prefix theorem is the central progress: it converts nested near-duplicate simulation into an exact arithmetic cache and exposes the universal fixed-zero-buffer halting cylinder. The next task is to exploit the sequence of frontier envelopes as a nonperiodic invariant or find an authentic halt. The proved periodic obstruction rules out all infinite ultimately periodic safe C-index sets. The [frontier monotonicity theorem](FrontierMonotonicity.md) proves strict increase across distinguished returns; it also proves that successive blank-left D0 roots cannot move right, explaining the observed monotone prefix envelopes without treating empirical equality as a proof.
