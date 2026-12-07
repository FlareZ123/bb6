# Congruence-adaptive exact prefix compression for F321

Agent 2, 2026-12-07. Work in progress, not a holdout verdict.

The preceding arbitrary-length roster (WordRosterCount) has passed the original-source closure, run [47772350948](https://github.com/FlareZ123/bb6/actions/runs/47772350948). This extension inserts an arbitrary necessary dyadic anchor congruence before enumerating words. It uses actual source rank and does not assume any bound on the number of Far letters.

Fix a dangerous non-Equal phase-one target 7R+168k+190=2^(24k+27), m=24k+21, P=2^m, L=42k+44. Write X=r+2 for the incoming shifted anchor with phase c=1 or 2. If its leading High length is h, set W=2^h(c+3), C=c+3+h, B=X+C. Then 7(A+D+5)<64P at the final pre-boundary state (A,D), hence at every earlier interior state by monotonic rank. Strip the leading High block. The remaining word is empty or Far-leading.

Assume a necessary congruence X=rho mod 2^n. For any Far-leading prefix u (even of an arbitrarily long actual feeder), let p=p_u, f=f_u, D0=2^weight(u). At its endpoint (b,e),
    p B = D0 W - f + 2 + b.
Consequently, with R0=D0 W-f+2,
    R0 <= p B < R0+10P,
because 7(b+e+5)<64P. The prefix code property 4(p-1)>=3D0 implies 10P<=p*2^n whenever weight(u)>=d=max(2,m+4-n). The interval then contains at most one B with B=rho+C mod 2^n, namely
    lo = ceil(R0/p), B=lo+((rho+C-lo) mod 2^n).
The integer lemma grid_first_eq is locally kernel-checked (Lean 4.36.0-rc2). The full original-source closure and axiom audit of GridPrefixSource.lean passed in [run 47798486101](https://github.com/FlareZ123/bb6/actions/runs/47798486101), head 86d799860fff47aba66a0815a2c81edc64fad7a6.

If a complete remainder word has weight <d, use its existing exact quotient candidate. Otherwise take a first crossing prefix of weight d or d+1, and use the single grid point above. Enumerating all words of weight <=d+1, one candidate per word, therefore covers all literal source feeders satisfying the assumed congruence, including empty words and all leading labels h<=m+1. No need for the previous three-wide long-prefix interval.

The new theorem source_interior_grid_roster gives membership in gridAnchorRoster k c n rho. Its exact list length is (m+2)(Fib(d+4)-1), including overapproximate candidates from non-Far-leading words. Thus for n=3 it uses d=m+1 rather than m+5, and for large n the reduction grows exponentially in n (until d reaches 2). The roster is an overapproximation: short quotient candidates may be nonintegral before division, prefix candidates may be outside the upper endpoint or fail other guards, and none is necessarily root reachable.

## Authentic-root cylinders

[GridRoot.lean](GridRoot.lean) connects the existing authentic valuation theorems to the executable roster. The possibilities are:
- phase one, X<=8 (finite exceptional set);
- phase one, X=0 mod8 (n=3);
- phase one, X=2^v+2 mod2^(v+1), v odd>=3 (n=v+1);
- phase two, X=2^v mod2^(v+1), v even>=2 (n=v+1).

The final rank cap gives v<=m+3=24k+24. Thus all valuation classes are finitely indexed, and high-valuation branches have correspondingly smaller prefix trees. These are necessary root conditions, not sufficient conditions for reachability. GridRoot was typechecked locally against the exact declaration interfaces; the full source gate is pending.

Next: exploit exact guard intervals and scale-local rank bounds to reject whole prefixes. This is not a new global Cover or decision of BB(6).
