# H013 stable typed markers and fourth overflow

Status: source accepted in Lean 4.36.0-rc2 at 8126c6d7de416876f873358da6bf7a9197007cf8, CI 47497651481; all printed theorem axioms matched the standard axiom gate. No new unconditional Cover row decision.

## Compositional normalization algebra

Let a typed marker P have signature (i,o,m,h) if every m consecutive i-returning D normalizations of an arbitrary good far word, with total primitive clock k, lift to one o-returning D normalization through P with clock h+k, preserving P. A checked finite oracle context is sufficient to prove such a signature; it is not necessary to replay the actual far word. H013TypedMarker.lean establishes:

* If P has type (j,o,m,h) and Q has type (i,j,n,c), PQ has type (i,o,n*m,h+c*m).
* Iterating a marker t times consumes m*t tail calls and contributes h*t primitive overhead.
* For i=C, o=F and a binary word of width w, r actual A pairs at alternating length a advance value by m*b, where b=2^(a+r)-2^a, provided value+m*b<2^w. The exact primitive clock satisfies K+10pop(out)=15r+(21+h+15m)b+10pop(in). Arbitrary good farther suffixes are preserved.

This is a general compositional algebra rather than one macro per observed tape. It can describe markers of arbitrary depth and width. The types of the fourth and fifth observed markers are (C,F,16,855) and (C,F,4,323). Their concrete prefixes are respectively 151014010101401401 and 15101401011401401.

## Fourth-marker overflow

For every n>=0, normalizing the fourth marker followed by 4(00)^(n+2) gives the fifth marker followed by 44400 4^n, at an F frontier in precisely 591+10n primitive steps. The oracle replies are C,E,C,C,C,C, with context cost 501 and tail carry costs 5, 5+10(n+3), 5, 15, 5, 25. Thus a binary word of width n+3 at even maximum becomes width n+4 at value 8.

The full A pair theorem A_fourth_overflow starts with alternating length a and value v, assuming v+16j+2=2^(n+3), j+1+t=2^a and 8+4t<2^(n+4). It ends at alternating length a+1, fifth marker, width n+4, value 8+4t, with exact cost
K+10pop(out)=15+21*2^a+1095j+383t+581+10pop(in).
This composes j ordinary fourth-marker normalizations, the exceptional normalization and t ordinary fifth-marker normalizations; all are F returns, so the existing A_pair_of_FIter theorem closes the real A section.

Example from the finite orbit: A34 has a=3, width 8, value 158. Here n=5,j=6,t=1, so the theorem predicts A36 with a=4,width 9,value 12. This is a parametric local path, not yet an authenticated blank-root proof of A34. The next fifth-marker overflow has a different pending C0 recovery and still needs analysis. Earlier source-accepted section and oracle machinery remain in STREAM-COUNTERS.md.

Preflight: local Lean 4.36.0-rc2 typechecked the complete proof bodies against exact-signature dependency stubs, with three temporary placeholder proofs for ctxEval reductions; those placeholders are **not** in the committed source. The actual CI target checks the full imports and uses kernel decision reduction for those three finite contexts. The actual exact-import source gate is now green.
