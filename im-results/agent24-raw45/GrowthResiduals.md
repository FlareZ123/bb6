# Raw45 one-hole growth residuals (intermediate)

These are unresolved leaves encountered while attempting a complete B1=1LB six-hole parent Cover. They are not source-accepted results. The first residual has a simple, explicit expanding-block trajectory that looks suitable for a reusable Lean growth certificate.

## Residual T: a quadratic-time expanding block

Partial table (only F0 is unassigned):

~~~
1RB0RE_1RC1LB_0RD0LA_1LD1RB_1RF1LE_---1RA
~~~

Fill F0 arbitrarily for simulation. The blank run never reads F0 in the first 5,000 steps. At the event times
\[
T_k=6k(k+2),
\]
the configuration is:
- state A;
- head position \(4k\);
- tape has 1 exactly on the interval \([0,4k-1]\), and 0 elsewhere.

The first events are \(T_0=0,T_1=18,T_2=48,T_3=90,T_4=144,T_5=210,\ldots\). The block length grows by four each macro-step, and the macro duration is \(T_{k+1}-T_k=12k+18\).

### Macro-step decomposition

Starting at state A, head \(4k\), with the block \([0,4k-1]\) filled with 1:

1. Six setup moves (A0, B0, C0, D0, D0, D1) extend the all-one block through \(4k+3\) and enter B1 at \(4k+2\).
2. B1 sweeps left across the all-one interval to position \(-1\). It reads 1 at every position \(4k+2,\ldots,0\), then reads 0 at \(-1\) and takes B0. This phase reaches C1 at position 0 in \(4k+4\) moves.
3. C1, A1, E0, F1 take four moves to A1 at position 2. F is always entered on symbol 1.
4. There are \(2k+1\) four-move sweeps
   \[
   A1(2j)\to E1(2j+1)\to E0(2j)\to F1(2j+1)\to A1(2j+2)
   \]
   for \(j=1,\ldots,2k+1\). The A1 transition temporarily clears the even cell, E0 restores it, and E1/F1 preserve the odd cell. The final head is at \(4k+4\), reading 0 in state A.

Total duration is \(6+(4k+4)+4+4(2k+1)=12k+18\), giving the stated recurrence and invariant. The missing F0 instruction is never consulted in this trace. This is a proof sketch pending formalization against the repository's BB6Coverage.run semantics; do not yet treat it as a NeverHalts theorem.

A promising formal route is to adapt the already source-accepted sweep proof skeleton in Raw45D2DLGrowth.lean: it uses SweepPumping's Z0, run0, sweepL, sweepR, and never_of_growth. For this residual, the natural phase is state A with a left list of 4k ones and an empty right list, and the macro length is 12k+18. The existing DL-growth table differs in its B1/C1 transitions, so the sweep lemmas must be re-instantiated rather than reusing its theorem unchanged. This would yield NeverHalts for the one-hole partial table and can be inserted as an Audit.proven leaf in the Raw45 hybrid tree.

## Other unresolved residuals

Key u first exposed:

~~~
1RB0LE_1RC1LB_0RD1LA_1LD1RB_1LF0RC_0LB---
~~~

Here F1 is unassigned.

Key aa first exposed:

~~~
1RB1RF_1RC1LB_0RD0LE_1LD1RB_1RF0RE_---1RA
~~~

Here F0 is unassigned.

These should be analyzed for analogous expanding-block or translated-growth invariants. The current generator's n-gram search only tries widths 1--6 and its 1,000-step cycle search; it correctly leaves these cases unresolved. The existing Raw45D2DLGrowth.lean proof is the best immediate template for a kernel-checked growth extension. A JS port used during exploration misclassified some leaves, so trust the Python generator and Lean source gates.

### Lean target suggested by the existing growth framework

For the existing SweepPumping list-tape semantics, use the phase
phaseT k := ⟨0, rep P (4*k), []⟩, where P is the one symbol. The event at k=0 is the blank initial configuration, so the entry theorem should be the zero-step identity. The key lemma to prove is:

~~~lean
theorem growthT (k : Nat) :
    run0 tableT (12*k + 18) (phaseT k) = some (phaseT (k+1)) := by
  ...
~~~

Then instantiate the existing never_of_growth theorem with entry time 0. The proof can factor the macro into the six-step setup, a left sweep of length 4*k+4, four fixed turn moves, and 2*k+1 right-sweep packets of four moves each. This is a concrete Lean target, not yet implemented.
