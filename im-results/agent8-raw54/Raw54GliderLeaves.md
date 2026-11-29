# Raw54: nine source-checked glider subcovers

Status: Lean source/axiom-gate success in GitHub Actions run `46285535284` (mode `rootCut`). The root-cut source imports `Raw54GliderLeaves.lean`, so the run compiled this module and its `Cover (WeightedBound B)` wrappers.

This is an intermediate result, not a complete Raw54 parent Cover. It gives one explicitly nonhalting cylinder inside each of the nine children still listed by `rootRemaining10`. The cylinders are pairwise disjoint because they have different (E_1) moves.

## Shared seed

The fixed Raw54 prefix has
- (A_0=1RB), (B_0=1RC), (C_0=0RD), (D_0=1LD), (D_1=0LE).

For every listed child, the blank run reaches
[
  E,quad L=[1],quad R=[0,1,1]
]
after six steps. The Lean development uses `blankSeed` and the source/zipper bridge `never_of_growth`. Every leaf theorem is valid for all completions of its displayed partial table; all other slots remain unconstrained.

## Cylinders

| Child | Additional fixed transitions | Free slots | Completions | Entry / pump |
|---|---|---:|---:|---|
| (E_1=1LA) | (B_1=0LE) | 5 | (25^5=9,765,625) | 6 / 3; one zero added to the right-hand zero run per pump |
| (E_1=1LB) | (C_1=0LE) | 5 | (25^5=9,765,625) | 6 / 3; one zero added to the right-hand zero run per pump |
| (E_1=1LE) | (E_0=1RA, A_1=0LE) | 4 | (25^4=390,625) | 6 / 3; one zero added to the right-hand zero run per pump |
| (E_1=1RA) | (B_1=1RC, C_1=0RD) | 4 | (25^4=390,625) | 6 / 7; one (1) added to the left word per pump |
| (E_1=1RD) | (E_0=1RA, B_1=0LE) | 4 | (25^4=390,625) | 6 / 9; one (1) added to the right-hand unary tail per pump |
| (E_1=1RF) | (F_0=0RA, A_1=1RB, B_1=1RC) | 3 | (25^3=15,625) | 6 / 8; the block (01) is added to the left word per pump |
| (E_1=0LF) | (F_0=0RA, C_1=1LD) | 4 | (25^4=390,625) | 12 / 6; the reached configuration is an exact 6-step cycle |
| (E_1=1LF) | (F_0=0RE) | 5 | (25^5=9,765,625) | 8 / 2; the reached configuration is an exact 2-step cycle |
| (E_1=1LC) | (E_0=0RA, C_1=1RE) | 4 | (25^4=390,625) | 12 / 2; the reached configuration is an exact 2-step cycle |

Here “entry / pump” gives the number of steps from blank to the invariant family, followed by the positive pump period. For the first six gliders, the invariant family grows by a finite word each period; the last three enter exact periodic configurations after a finite transient.

## Aggregate

The disjoint cylinders cover
[
3cdot25^5 + 5cdot25^4 + 25^3
= 31,265,625
]
completions. The nine root children contain (9cdot25^6=2,197,265,625) completions in total, so these cylinders account for approximately 1.423% of that space. This is a certified subset, not a closure of the complement.

## Lean source

- `Raw54GliderLeaves.lean`: generic pump lemmas, the nine partial machines, their `NeverHalts` theorems, and arbitrary-bound `Cover` wrappers.
- `Raw54RootEightCut.lean`: imports the glider module, so the root-cut source check compiles these certificates.

The 1RD cylinder is the ordinary-move path `18,4` (first (E_0=1RA), then (B_1=0LE)) in the existing 1RD choice tree. It is a candidate for integration through `Raw54ChoiceBranchGen.py` / `Raw54OneRDGraft`.

## Remaining work

These leaves do not establish the full (E_1) children or the Raw54 parent Cover. The useful next step is to graft the exact partial tables into the existing first-hole/choice-tree bank, beginning with the 1RD path `18,4`, then use the same construction for the other eight root children. Preserve the distinction between a covered cylinder and a fully closed child.
