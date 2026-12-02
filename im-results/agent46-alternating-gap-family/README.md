# Exact alternating-gap sweep reduction for nine unresolved representatives

**Strongest reduction for six variants:** [one-stack canonical return](section.md) gives an exact counted map from the authentic left gap word [2,0,2] to itself at successive right-(2,1) sections, eliminating the right-run list from the iterated state. For bounded gap alphabets it is a finite-state transduction; a regular inductive separator would decide a machine. The [counted local rules](gap-run.md) justify this map and [bulk acceleration](bulk.md) supplies finite experiments. All nine decisions remain open in this dossier; the three other variants need separate treatment.

Tables share `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_`. The F0 slot is respectively 1RA, 0LC, 0RB, 1LA, 0RE, 1LC, 0LE, 1LB, 0RA; F1 is undefined. These are H043, H082, H089, H182, H188, H197, H281, H461, H495 in the 29 November 515-representative roster. None appears in its pending overlay. A common reduction is therefore useful across nine distinct outstanding groups.

Use the notation A(L,R) with L in nearest-first order, R in physical left-to-right order, and R including the scanned cell. Concatenation is written by juxtaposition. U and V are arbitrary untouched tails. A right tail omitted at a base case is all zeros. Costs count successful primitive transitions; an undefined instruction is not counted.

## Exact local laws

| Input | Output | Cost |
|---|---|---:|
| A(U,011010V) | A(0001U,01V) | 6 |
| A(U,01) | A(U,1101) | 6 |
| A(U,011) | A(0011U,1101) | 18 |
| A(0001U,1V) | A(U,11010V) | 4 |
| A(U,010101V) | A(001U,011V) | 5 |
| A(1U,11V) | A(U,011V) | 3 |
| A(0000U,11V) | A(U,010101V) | 4 |
| A(011U,11V) | undefined F1 | 3 |

Every row follows by stepping the literal table on the finite displayed cells only, without reading either opaque tail.

All nine share blank entry A(0011001,1101) after 32 steps, since no F instruction occurs along that prefix.

## Derived section and countdown

Define S(L,n)=A(L,11(01)^n) for odd n>=1. For arbitrary U and r>=0 the forward sweep is

- A(U,011(01)^(2r+1)) -> S((0001)^(r+1)U,1), cost 6r+12.
- A(U,011(01)^(2r)) -> S(0011(0001)^r U,1), cost 6r+18.

The first row is repeated r+1 times, followed by its respective base case; in the even case it repeats r times. The fourth local identity pops each 0001 block while adding two to n. Consequently:

- S(0001U,n) -> S(U,n+2), cost 4.
- S(1U,n) -> S(U,n+2), cost 5n+14.
- S(0000U,n) -> S(001U,n+2), cost 5n+20.
- S(011U,n) has a literal F1 halt query after three successful moves.

The third identity follows from the fourth-left local branch, the five-step shift of a pure alternating right tail, and the odd round trip. It consumes four zero bits and replaces them with 001. This is not a claim that the displayed section is always the *first* section return; intermediate section visits are allowed.

For H043 (F0=1RA) the remaining prefix 010 has the exact reset

```
S(010U,n) -> S(0011(0001)^((n-1)/2)0011U,1), cost 3n+24.
```

Indeed the first four moves through F0 give A(1U,(01)^(n+2)); the five-step alternating shift gives A(0011U,011(01)^(n-1)); the even sweep finishes. This exposes a single left stack and a unary alternating-tail parameter. The remaining 001-prefix branch contains an unbounded left scan; it must be handled before any complete root classification. The eight other F0 resets also remain to be incorporated.

Run `node check.js` for direct, opaque-tail verification of the finite laws and finite cross-checks of the derived formulas. The infinite identities are justified by the explicit concatenation/induction above, not by finite testing. This is an intermediate exact reduction, not a nonhalting certificate, nor a determination of BB(6). No Lean compilation claimed.
