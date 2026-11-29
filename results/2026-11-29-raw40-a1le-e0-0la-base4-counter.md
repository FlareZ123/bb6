# Raw40 A1=0LE / E0=0LA: exact weighted maximum 5,992 and arbitrary-carry nonhalting proof

## Theorem

Let
`p = 1RB0LE_1RC---_0RD---_1LD1LA_0LA---_------`,
the five-hole partial machine with the fixed Raw40 prefix
`A0=1RB, A1=0LE, B0=1RC, C0=0RD, D0=1LD, D1=1LA, E0=0LA`.
For every complete six-state, two-symbol machine (m) compatible with (p),
[
  operatorname{WeightedScore}(m) le 5992.
]
The bound is sharp: a compatible machine halts after 5,990 ordinary
transitions, followed by the final halt query and one blank delay. Its
weighted score is (5990+1+1=5992). Thus the exact weighted maximum over
all completions of (p) is **5,992**.

The original-source Lean theorem is
`BB6.Agent19Raw40.Raw40A0LEE00LA.exact_weighted` in
`im-results/agent19-raw40-cut/Raw40A0LEE00LAExact.lean`.

## Universal upper bound

The frozen child recipe partitions all 3,503 canonical open IDs exactly
once:
- 2,932 reusable FAR codes;
- 558 compact DFA certificates;
- 5 translated-cycle certificates;
- 1 symbolic certificate;
- 7 late queries.

The source-generated universal theorem `all` covers every compatible
completion. The exact root combines it with the explicit witness trace and
proves both the 5,992 upper bound and sharpness for every smaller bound.

## Arbitrary-carry invariant for the difficult open leaf

The remaining open ID 1587 is
`1RB0LE_1RC0RF_0RD---_1LD1LA_0LA1RD_1LE1RB`.
Its nonhalting proof is formalized in
`im-results/agent19-raw40-cut/Raw40E00LA1587.lean`.

At blank-left A configurations, the right word has the form
(P^{n+1}R), where (P=0011) and (R) belongs to a grammar
`GoodTail`. A right sweep changes each repeated block to (Q=0111).
The tail grammar tracks four base-four digit blocks:
[
D_0=0000,quad D_1=1110,quad D_2=0001,quad D_3=1111.
]
The inductive `carryDigits` theorem handles arbitrarily many overflow
digits, including the implicit-zero terminal digit. A return sweep restores
the (P)-prefix; even-to-odd transitions increase its repetition count.
Every `GoodTail` has a positive-cost successor, and the blank-tape entry
reaches the invariant after eight moves. The theorem `arbitrary` therefore
constructs runs of unbounded length, and `never` proves that every machine
compatible with this open-leaf table is nonhalting.

This is an inductive counter invariant, not a bounded simulation or an
extrapolation from a finite trace.

## Exact witness

The witness machine is defined in
`Raw40A0LEE00LAExact.lean`. Its checked zipper trace is
`zrun witnessPartial 5990 start = some witnessEnd`; the theorem
`witness_halts` derives the 5,990-step halt, and
`witness_delay` proves that the delay value 1 is available. Together these
establish the lower bound 5,992.

## Formal verification

- Universal child source: `Raw40A0LEE00LAAll`, regenerated from
  `e0-0LE-0LA-recipe.json`.
- Exact theorem root: `Raw40A0LEE00LAExact.lean`.
- Nonhalting invariant: `Raw40E00LA1587.lean`.
- Original-source Lean 4.36.0-rc2 CI: [run 46285493220](https://github.com/FlareZ123/bb6/actions/runs/46285493220).
- Tested repository commit: `dd79115382f15c84d452238f8e823e6fe9ef154a`.
- Status: source-closure job and theorem-axiom audit passed.

## Scope

This is an exact result for one five-hole child cylinder and a formal
nonhalting theorem for one of its difficult open leaves. It does not prove
the enclosing seven-hole Raw40 parent, the ten-family parent soundness
theorem, or a reduction of the global Canonical37 frontier. It is a
source-verified mathematical component of the Raw40 parent refinement.
