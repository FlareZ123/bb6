# Raw40 A1=0LE / E0=1RD: exact five-hole weighted maximum 1,574

## Theorem

Let
`p = 1RB0LE_1RC---_0RD---_1LD1LA_1RD---_------`,
the five-hole partial machine obtained by fixing the Raw40 prefix
`A0=1RB, A1=0LE, B0=1RC, C0=0RD, D0=1LD, D1=1LA, E0=1RD`.
For every complete six-state, two-symbol machine (m) compatible with (p),
[
  operatorname{WeightedScore}(m) le 1574.
]
The bound is sharp: there is a compatible machine whose first halt query
has weighted score 1,574. Equivalently, the exact weighted maximum over
all completions of (p) is **1,574**.

## Finite cover and attainment

The complete frozen open-leaf partition has 2,933 leaves:
- 2,554 FAR codes;
- 372 compact certificates;
- 4 translated-cycle certificates;
- 3 late queries.

These categories are disjoint and sum to the full open count. The universal
upper-bound theorem is imported from `Raw40A0LEE01RDAll` and used by
`Raw40A0LEE01RDExact.exact_weighted`.

The attaining machine is defined explicitly in
`im-results/agent19-raw40-cut/Raw40A0LEE01RDExact.lean`. Its checked
`zrun` trace reaches state 5 after 1,573 ordinary transitions, with tape
`[true,false] ++ rep [true] 32`; the zero-delay halt query contributes the
final weighted unit. The compatibility proof checks every defined
transition against (p). The theorem also proves that no smaller bound
can hold for every compatible completion.

## Formal verification

- Lean source: `im-results/agent19-raw40-cut/Raw40A0LEE01RDExact.lean`
- Audited theorem: `BB6.Agent19Raw40.Raw40A0LEE01RD.exact_weighted`
- Original-source Lean 4.36.0-rc2 CI: [run 46285539740](https://github.com/FlareZ123/bb6/actions/runs/46285539740)
- Tested repository commit: `b61642b52b555fb209ef91ac9de200d1e924f0ab`
- Status: the source-closure job and theorem-axiom audit passed.

## Scope

This is a complete exact result for one five-hole child cylinder. It is not
a Cover of the enclosing seven-hole Raw40 parent, does not establish the
ten-family parent soundness theorem, and does not remove a hypothesis from
the accepted Canonical37 global frontier. Its value is as a source-verified
component of the Raw40 parent refinement.
