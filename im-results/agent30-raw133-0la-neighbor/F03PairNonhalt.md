# Paired F03 nonhalting by a self-dilating segment map

**Result (source-accepted, exact):** both literal partial tables below have an infinite defined blank-tape orbit. All completions of their E1 holes are therefore nonhalting. An 8-step framed growth cycle (and hence a 16-step double cycle) in a quotient of an exact recursive segment map supplies the all-time argument; no inference from a bounded trajectory is needed. The standalone segment calculus and all-time seed theorem compile locally under Lean 4.36.0-rc2; original-source transport and three-leaf graft passed [CI run 47638568942](https://github.com/FlareZ123/bb6/actions/runs/47638568942), artifact 15982668091, with standard axiom audit.

```
p0 = 1RB0LF1RC0RB0RD0RB1LE0RB0LA---0LC0LD
p1 = 1RB0LF1RC1LC0RD0RB1LE0RB0LA---0LC0LD
```

The previous [run-token reduction](F03PairRunMacro.md) proves the elementary A-boundary identities and the B1 guard throughout the right scan. Use it for the original-tape semantics. In particular **do not** exclude the safe 1100 branch followed by a one: this branch genuinely occurs in the normalized orbit. The recursion below handles arbitrary nesting of its gap-3 separators.

## Exact segment function

Words here are nearest-first left stacks, with implicit infinite zero padding. Write B(n)=1 0^(n+1), n>=1. Let G_m be a partial string function, defined by finite derivations of these equations (F=G_1):
```
G_1(0 X)             = 1011 X
G_m(10 1^j 0 X)      = B(m+j) F(X)          j>=0
G_m(11 1^j 0 X)      = B(m+j) F(X)          j>=1
G_m(1100 X)          = G_(m+1)(F(X))
G_m(1101 X)          = undefined (E1 query).
```
Only finite evaluation derivations are used below; no claim of totality of G is needed. In the last safe equation first evaluate F(X), then evaluate G_(m+1) on its result. Every finite result begins with 1.

### Why these are exact machine semantics

At an A boundary maintain an active segment of right runs separated by two zeros, with first run length m, followed by any previously emitted runs, and either a three-zero delimiter followed by an older segment or the blank end. Previous output runs are stored in reverse chronological order. Suppose a finite evaluation G_m(W)=V exists. Run from left word W until the active segment has been scanned; the new left word is the chronological expansion of the previously emitted runs (each n becomes B(n)), followed by V. If the segment had a delimiter, the older first run increases by 1; if it ended at blank, the new right list is [1].

Proof is induction on the finite evaluation derivation:
- For W=0X the active first run is 1. The A0 scan from the run-token reduction consumes the current segment and yields B(previous outputs in chronological order) 1011 X. A gap-3 separator merges the newly written terminal 1 into the older first run; the blank case gives [1].
- For 10 1^j 0 X the grouped A1 rule performs j incrementing returns and the final 100 pop, in 7j+5 steps. It pushes a new singleton and changes the old first run from m to m+j, appending one output run. The same holds for 11 1^j 0 X, j>=1, starting with the 111 return. Apply the induction hypothesis with that run appended.
- For 1100 X the four-step A1 rule pushes a fresh singleton before a gap-3 delimiter, with the older segment unchanged. The first recursive derivation F(X) evaluates the fresh segment, returning left word F(X) and increasing the older first run to m+1. The second derivation evaluates G_(m+1) with the old output history. This establishes the nested equation, including the case X starts one. The intermediate segment is finite in every use because its evaluation derivation is finite.

The shape invariant used here is that an A0 boundary has first right run 1; every A1 pop pushes one, and nested scan returns A1 with a larger first run, never A0. The elementary right scan erases B1 only after an explicitly written zero, so the exact one-to-three-step bridge in F03PairBridge applies to every such step for p1; the A1 rules are identical in both tables. This induction proves positive primitive cost for every finite segment evaluation for both tables.

### Authentic blank-accessible section

Let C(k,W) mean A with left word 00 W and right list of k>=1 singleton runs, all gaps 2. A direct blank prefix reaches C(2,01011) at p0 step 53 and p1 step 59. In the formal finite-list implementation, an equivalent blank zipper with 18 explicit zero cells on the left reaches the section with W=01011 followed by 12 explicit zeros, enough for every seed derivation. No implicit extension is used in the inductive calculus. For any finite F(W)=V,
```
C(k,W) -> C(k+1,V).
```
Indeed the first A0 scan produces (100)^(k-1)1011 0 W, right [1]. The k-1 ordinary 100 pops restore [1]^k. Parsing 10110 then produces an output run 3, giving right [1,3,1^(k-1)] and left W. Apply the segment lemma with these prior outputs. The next blank-end scan produces (100)^(k-1) B(3) V, right [1]. Pop k-1 copies of 100 and the first 100 of B(3)=10000; this leaves 00 V and k+1 singleton runs. All these are safe positive-cost macro steps. Thus arbitrarily many defined F iterates from the seed imply arbitrarily long defined primitive blank prefixes.

## Prefix dilation

For every word X, on the finite derivations in question,
```
F(100 X)    = 100 F(X)
F(00 X)     = 10110 X
F(10110 X)  = 10000 F(X)
F^2(00 X)   = 100 00 F(X).
```
Consequently if F has n defined iterates from X, it has at least n from 100 X, and at least 2n from 00 X. More precisely F^(2n)(00 X)=(100)^n 00 F^n(X); the odd iterate is (100)^n 10110 F^n(X). These formulas follow by induction on n from the displayed identities, including the existence of all intermediate evaluations. It is therefore sound to strip any finite leading concatenation of 100 and 00 for the purpose of proving arbitrarily long defined F orbits. This is a dilation, not an equality of primitive clocks.

Define H(X) by one finite F evaluation followed by greedily stripping leading 100/00 (in that order). For any finite H orbit of n steps, the original seed has at least n defined F steps: induct backward from the final word, adding a finite F evaluation and applying the prefix-dilation lemma to the stripped prefix. Hence an infinite H orbit suffices.

## Framed 16-step growth

Let P=010000010000 and Q=1011. For **every untouched suffix X** (not just the actual trajectory),
```
H^16(P X) = P Q Q X.
```
The finite exact prefix calculation below uses the G equations. Each row has an arbitrary identical suffix X after both displayed prefixes; none of the recursive evaluations or prefix stripping inspects X. Odd-numbered output rows (1,3,...,15, zero-based) strip exactly 100 then 00; the others strip nothing.

| i | Input prefix | F output prefix | H output prefix |
|---:|---|---|---|
|0|010000010000|101110000010000|101110000010000|
|1|101110000010000|100000101100010000|0101100010000|
|2|0101100010000|1011101100010000|1011101100010000|
|3|1011101100010000|1000001000000101100|01000000101100|
|4|01000000101100|10111000000101100|10111000000101100|
|5|10111000000101100|10000010110000101100|010110000101100|
|6|010110000101100|101110110000101100|101110110000101100|
|7|101110110000101100|100000100000100001011|0100000100001011|
|8|0100000100001011|1011100000100001011|1011100000100001011|
|9|1011100000100001011|1000001011000100001011|01011000100001011|
|10|01011000100001011|10111011000100001011|10111011000100001011|
|11|10111011000100001011|10000010000001011001011|010000001011001011|
|12|010000001011001011|101110000001011001011|101110000001011001011|
|13|101110000001011001011|100000101100001011001011|0101100001011001011|
|14|0101100001011001011|1011101100001011001011|1011101100001011001011|
|15|1011101100001011001011|1000001000001000010111011|01000001000010111011|

For example row 3 has ordinary first token 101110 (m=1,j=3), then nested 1100. Its inner F on the remainder starts zero, giving 1011 followed by its unchanged tail; the continuation G_2 reads 101110 (m=2,j=3) and then a zero base. Row 7 similarly uses a nested 1100, followed by G_2 on 10110 and then G_1 on another 10110. The executable checker replays every finite derivation using an opaque suffix; reaching or reading past the specified prefix is an error.

The authentic H seed 01011 reaches
```
P Q Q 01000101101011
```
after 34 exact H evaluations, checked by the companion script. Induction using the framed cycle gives H^(34+16n)(01011)=P Q^(2+2n) 01000101101011 for every n>=0, with all intermediate evaluations defined. By dilation, F has arbitrarily long defined iterates; by the C-section return lemma, both machines have arbitrarily long defined blank prefixes. Their missing row E1 is never queried. All completions are nonhalting and have Cover at every bound, as certified by the original source interface.

## Acceptance boundary

This is an all-time paper proof, with exact finite derivation checks, not a sampled growth conjecture. Source acceptance requires formalizing segment evaluation as an inductive relation, the C return, prefix dilation, the 34-step seed and framed 16-step cycle, and weighted Cover transport. The complete accepted chain is F03PairSegment.lean (seed_live), F03PairTransport.lean (eval_run, C_return, padded_live, never, cover), and F03ThreeGraft.lean (remaining_count and cover_of_remaining). The pinned raw133-f03-graft.yml stage three consumes the accepted five-leaf artifact; the workflow succeeded in run 47638568942. No accepted global decrement yet; Canonical37 remains the global theorem.
