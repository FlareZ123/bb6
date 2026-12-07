# OneRE/1LF R100 and R101: shared exact two-phase invariant

Frozen literals (A1 missing):
- false: `1RB---1RC0RD0RD1RE1LB1RA1LF0LB1RD0LF`
- true: `1RB---1RC0RD0RD1RE1LB1RA1LF1RE1RD0LF`.

Use original finite zipper (left includes scanned cell).
A(r) = (A,0101110,000 r).
E(b,n,r) = (E,b 1^(n+5) 01110,r).

For arbitrary finite r, b and n (including empty right tail), exact macro transitions:
- A(r) -> E(headD(r,0),0,tail(r)) in 6.
- E(1,n,r) -> E(headD(r,0),n+1,tail(r)) in 5 for R100, 1 for R101.
- E(0,n,r) -> A(0^n 1 r) in 10+n.

The last rule uses F's exact n-step all-one erasure sweep; the other rules are literal kernel reductions. In particular every A entry scans zero, so both partial machines have arbitrarily long defined prefixes. Exact blank entry after 35 steps is A(1) for both variants. No extrapolation from exponential return samples is needed.

Local Lean 4.36.0-rc2 accepted macroStep/entry/growth (copied original finite zipper definitions; propext, Quot.sound only). The original-source never theorem is gated in the shared parallel workflow. No global decrement until accepted exact receiver.
