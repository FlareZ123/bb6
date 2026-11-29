# I9 first-return expansion potential

**Status:** a new conditional invariant for the exploratory first-return model. The arithmetic inequality is Lean-checkable; the machine-specific suffix-growth bound and full original-source bridge remain to be proved. This is an intermediate result, not a BB(6) bound or a nonhalting theorem.

## Model and recurrence

The exact-integer probe is `im-results/agent32-cryptid-D-3adic-orbit/probe.js`. Its state is `(n,w)), where `n` is the affine parameter and `w` is the finite binary suffix. For residue (r=n\bmod 3), put (d_0=3,d_1=4,d_2=2). A successful first-return step returns ((c,w')) and updates

[
n' = 8\frac{n-d_r}{3}+c,
\qquad
3n'=8(n-d_r)+3c.
]

Here (c\ge0), and (d_r\le4). The probe's first two I9 steps are

[
(9,\epsilon)\to(27,\epsilon)\to(75,\epsilon),
]

also matching the first two regular steps of `BB6.DRootL.step` in `im-results/agent2-root-language-exit/DRegularFirstExit.lean`.

## Potential

Define

[
P(n,w)=n-4|w|-48.
]

The key machine-specific estimate suggested by the code is

[
|w'|\le |w|+8
]

for every successful first-return step. Assuming this estimate, the affine recurrence gives

[
\begin{aligned}
3P(n',w')
&=3n'-12|w'|-144\\
&\ge 8n-32-12(|w|+8)-144\\
&=6P(n,w)+2n+12|w|+16.
\end{aligned}
]

Consequently,

[
P(n',w')\ge 2P(n,w)+\frac{2n+12|w|+16}{3}>2P(n,w).
]

The initial potentials are (-39,-21,27), so the model enters the positive region after two steps. If all later steps remain defined and the suffix estimate holds, then for every (t\ge2),

[
P_t\ge27\cdot2^{t-2},
\qquad
n_t\ge27\cdot2^{t-2}+4|w_t|+48.
]

Thus the modeled orbit cannot be periodic or remain bounded: its affine parameter grows at least exponentially for as long as the first-return map continues. This does **not** exclude a finite terminal step, and it does not prove that the exploratory model is source-equivalent to every physical blank-root transition.

## Why the suffix estimate is plausible

The implementation suggests a short structural proof:

- The (r=2) branch removes the first symbol and canonicalizes, so suffix length does not increase.
- The (r=1) branch runs the guarded `eStep` for at most eight guard symbols. Each successful `firstExit` preserves `left.length + suffix.length`: a right move pushes one symbol left while removing one from the suffix; a left move with nonempty left pops one symbol and prepends it to the suffix; a left move at the empty boundary returns a suffix of the same length. Each guard symbol can therefore increase suffix length by at most one.
- The (r=0) branch either strips two or three leading symbols at each loop iteration, or invokes the same guarded `eStep` on a shorter suffix.

This reasoning is a proof plan, not yet a Lean theorem. In particular, termination of each `firstExit` call must be supplied by the appropriate source/regular-section hypotheses; the length invariant is conditional on a successful exit.

## Formal artifact and next work

[I9GrowthInvariant.lean](I9GrowthInvariant.lean) formalizes the arithmetic implication: the affine recurrence, (d\le4), nonnegative (c), and the eight-symbol suffix bound imply potential doubling. The theorem is deliberately conditional so the remaining machine-specific obligation is explicit.

Next:
1. Formalize the `firstExit` stack-length invariant and the eight-guard `eStep` suffix bound.
2. Connect the full `(n,w)` first-return step, especially the E packet, to the original-source DRegular/packet-reentry theorems.
3. Only after that source bridge, use the exponential escape result to rule out cycles in the authentic I9 trajectory.

Do not interpret this as proof of nonhalting: an undefined/terminal step remains possible, and the source connection is still open.
