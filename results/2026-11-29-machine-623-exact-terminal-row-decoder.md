# Exact terminal-row decoder for machine #623

## Scope

This result concerns the six-state, two-symbol machine

**1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA**

(the exact target declaration is **BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA**). The table occurs verbatim in the [current 515-group community holdout roster](../resources/11-29-2026-BB6_holdouts_515.txt) and has three literal variants in the [1094-table equivalence roster](../resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt). It is not one of the nine groups in the [29-November pending-proof overlay](../resources/11-29-26-new-holdout-reductions.txt).

The theorem below is a complete characterization of **even-first-counter terminal states at each fixed minimum counter**. It is not a blank-root nonhalting proof and does not decide this machine.

## Recursive failure-budget language

For a block count \(b\), define the finite list \(F(b)\) recursively by

\[
F(b)=
\begin{cases}
[] & b=0,\\
\{a-1:a\in F(b/3-1),\ a>0\} & b\equiv0\pmod3,\\
[0]\mathbin{++}\{a+1:a\in F(b/3)\} & b\equiv1\pmod3,\\
\{a+1:a\in F(b/3+1)\}\mathbin{++}
  \begin{cases}[0]&0\in F(b/3),\\[]&0\notin F(b/3)\end{cases}
  & b\equiv2\pmod3.
\end{cases}
\]

The residue-two zero-budget branch is essential: it is included exactly when zero occurs in the lower quotient's failure list. The Lean definition is **failureBudgets** in [FailureBudgetDecoder.lean](../im-results/agent27-623-root-scan/FailureBudgetDecoder.lean).

The source recurrence is related to the simpler flat recurrence by the original-source theorem **flatB_eq_drainB**. A strong induction on \(b\) proves, for all \(a,d\),

\[
a\in F(b)\quad\Longleftrightarrow\quad \operatorname{flatB}(a,b,d)=\texttt{none},
\]

and hence, through the source equality,

\[
a\in F(b)\quad\Longleftrightarrow\quad \operatorname{drainB}(a,b,d)=\texttt{none}.
\]

The proof handles all three residue classes and the residue-two zero case. Supporting structural lemmas show that recursive descendants at a fixed depth occupy at most two consecutive block counts (**desc_width**) and that the dependency depth contracts under the half-power bound (**desc_depth**).

## Exact terminal-row theorem

Define the candidate list at minimum counter \(q\) by

\[
\begin{aligned}
C(q)={}&\{(q+5+A,q):A\in F(q+3)\}\\
&\mathbin{++}\{(q+2+A,q):A\in F(q+2)\}\\
&\mathbin{++}\{(q,q+A-4):A\in F(q-1)\}\\
&\mathbin{++}\{(q,q+A-1):A\in F(q+1)\}\\
&\mathbin{++}[(q,q),(q+1,q),(q+2,q),(q+3,q),(q+4,q)].
\end{aligned}
\]

**terminalRow(q)** filters this list to pairs \((a,d)\) satisfying \(a\) even, \(\min(a,d)=q\), and the exact source terminal test. The latter includes axis, off-cone, and near-diagonal cases; it is not restricted to a chosen growth cone.

**Theorem (mem_terminalRow_iff).** For every \(q,a,d\in\mathbb N\),

\[
(a,d)\in\operatorname{terminalRow}(q)
\quad\Longleftrightarrow\quad
a\equiv0\pmod2\ \land\ \min(a,d)=q\ \land\
\operatorname{highLevelNext}(D(a,d))=\texttt{none}.
\]

There is no gap cutoff, cone hypothesis, upper bound on \(q\), or restriction to a finite range in this statement. In particular, for every fixed \(q\), the list is an exact finite enumeration of all terminal states whose first counter is even and whose minimum counter is \(q\). The proof also establishes that the axis \(a=0\) is not terminal.

The complete definitions and proofs are in [FailureBudgetDecoder.lean](../im-results/agent27-623-root-scan/FailureBudgetDecoder.lean); the derivation and case analysis are documented in the [decoder dossier](../im-results/agent27-623-root-scan/FailureBudgetDecoder.md). The flat recurrence adapter is [FlatDrainChargeSource.lean](../im-results/agent27-623-root-scan/FlatDrainChargeSource.lean), linked to the original [Agent49 flat-drain source](../im-results/agent49-parity623/FlatDrainSource.lean) and [parity/source machine](../im-results/agent49-parity623/Parity623Source.lean).

## Original-source verification

In GitHub Actions run [46285986671](https://github.com/FlareZ123/bb6/actions/runs/46285986671), the original-source compile reached the decoder module and printed these theorem axiom profiles:

- **terminalTest_iff**: **propext**, **Quot.sound**;
- **mem_terminalRow_iff**: **propext**, **Classical.choice**, **Quot.sound**.

Neither profile contains **sorryAx**. The overall **exact-root-tree** workflow later failed in the separate blank-root ancestor-tree integration; that failure does not invalidate the independently compiled decoder declarations, but it means the combined blank-root theorem is **not** certified by this run. The decoder itself is source-checked against the original recurrence, not merely against a normalized simulator.

## What remains open

A blank-root halt would still need to be shown to reach one of these exact terminal rows, or the rows would need to be excluded for all authentic root histories. The finite 9,968-window exact-seed replay in [ExactSeedEdgeProduct.md](../im-results/agent27-623-root-scan/ExactSeedEdgeProduct.md) supplies computational evidence and a low-boundary/low-extension interface, but it does not establish all-time closure. The integrated four-step blank-root tree is being repaired separately in [ExactRootTerminalTree.lean](../im-results/agent27-623-gap-two-three-step/ExactRootTerminalTree.lean).

Thus this result is an exact, source-certified terminal-state classification for an active BB(6) holdout—not a halting or nonhalting verdict.


## Four-step exact blank-root terminal forest

The source-faithful exact-root-tree development now gives a necessary-and-sufficient reduction of halting to a hit of an explicit finite set. In `im-results/agent27-623-gap-two-three-step/ExactRootTerminalTree.lean`:

```lean
halt_iff_rootForest_hit :
  BusyBeaver.IsHalt target ↔
    ∃ q t u v, run t = some (.D u v) ∧ (u,v) ∈ rootForest q
```

Here `rootForest q` is obtained by taking every exact terminal row at minimum counter (q), then enumerating all four-step guarded inverse-parent paths. The guard `ready` is checked at every level; invalid decoder rows are not admitted. The finite list has the explicit scale bound

[
  2(q+3)\le 3^\ell
  \quad\Longrightarrow\quad
  |\operatorname{rootForest}(q)|\le16(4\ell+5).
]

The reverse implication is also formalized: any hit of the forest reaches an exact terminal row in four source transitions and then halts on the fifth high-level step. Thus the forest is not merely a necessary over-approximation.

**Verification.** Pinned-source workflow run [46303502034](https://github.com/FlareZ123/bb6/actions/runs/46303502034) passed the full dependency closure and the separate axiom audit. The theorem `halt_iff_rootForest_hit` depends only on `[propext, Classical.choice, Quot.sound]`; its proof has no `native_decide`, `Lean.ofReduce`, or `sorryAx` dependency. To obtain this profile, all 26 finite root checkpoints at steps 32–55 in the four supporting modules were replaced by `decide +kernel`; the independent checkpoint test passed in run [46303005986](https://github.com/FlareZ123/bb6/actions/runs/46303005986).

**Interpretation boundary.** This is an exact reduction of the #623 halting question to a (q)-indexed family of finite root-state sets. It does not bound (q), show that the authentic blank-root orbit avoids every `rootForest q`, or decide #623. The all-time root-reachability/exclusion problem remains open.
