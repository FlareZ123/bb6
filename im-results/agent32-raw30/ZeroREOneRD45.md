# Raw30 / ZeroRE / 1RD row 45: all-time packet invariant

**Literal:** `1RB---1RC0LD0RD0RE1LB1LF1RD1RA1RC0LB` (only A1 missing). **Conclusion:** the blank-start run never queries A1, hence every completion is nonhalting. This is a paper proof using finite literal transition identities and induction; a Lean certificate and integration into the parent Cover are separate obligations.

## Notation and invariant

Write Q(L,R) for the control state and nearest-first tape strings, with L strictly left of the head and R including the scanned square. Both exterior tails are blank unless L or T denotes an arbitrary untouched suffix. Set
```
P(n) = 10 1^n
a = 01, b = 001, c = 011
C(u) = b^(2u-1) a c     (u >= 1)
N0 = aa | a ((bb)+ a)* (b | (bb)+) aa
N = (bb)* N0
S = b(bb)* (aaaaa | aaa b(bb)* N0)
```
Here + and * are positive and arbitrary repetition; juxtaposition concatenates. Let the section family be all
```
A(P(6u1)...P(6uk)P(6v+5), C* (epsilon | N | S)),
k,v >= 0, all ui >= 1.
```
The exact blank prefix reaches A(P(5),aa) at transition 74, inside the family.

## Finite transition identities

All rows below are primitive-transition identities, not sampled macro traces. L and T are arbitrary tails. The companion [literal kernel checker](ZeroREOneRD45.js) rejects any attempt to read an opaque tail.
```
A(P(1)L,bb T)   -> A(P(7)L,T)       32
A(L,bac T)      -> A(P(6)L,T)       20
A(L,0010 T)     -> D(P(2)L,T)        4
A(L,010 T)      -> D(L,100 T)         2
D(10 L,10 T)    -> D(1011 L,T)       8
D(10 L,11 T)    -> A(1011 L,T)       8
D(P(2)L,0 T)    -> D(L,1 aa T)        4
F(P(2)L,11 T)   -> D(L,1 a b T)       4
D(111 L,1 T)    -> D(L,1 b T)         3
D(1 L,1 T)      -> F(L,11 T)          1
D(11 L,1 T)     -> B(L,101 T)         2
B(blank,101 T)  -> A(P(5),T)         29
D(blank,1 b T)  -> A(P(5),T)         28
A(L,blank)      -> F(L,11 aa)        12
```
The first identity gives A(P(n)L,bb T) -> A(P(n+6)L,T) for every n>=1, by absorbing the other n-1 ones into the untouched L tail. The three-step D identity iterates for every j>=0, removing 3j left ones and prepending b^j just after the scanned one.

## Exact sweep lemmas

D(10 L,10 T) extends the first P packet by two ones. Apply this first to D(P(n)L,100 T), then the four-step D identity and the three-step cycle.

* For n=6u (u>=1) this gives D(P(6u)L,100 T) -> D(L,1 b^(2u) aa T), cost 6u+12.
* For n=6v+5, after the three-step cycle 2v+1 times, the remaining two ones use the two-step D-to-B rule, then B's blank boundary rule. This gives D(P(6v+5),100 T) -> A(P(5),b^(2v+1) aa T), cost 46+6v.

In particular, for T=1W, aa1=ac and the nonbottom output is 1 b C(u) W. By induction on the number of nonbottom packets the D sweep, started at 1 b W, returns to A(P(5), C(v+1) C(uk)...C(u1) W). Its cost is positive; all steps are defined.

For F with R=11 W, first use the four-step F identity. For n=6u, iterate the three-step D identity 2u-1 times then D-to-F once. For n=6v+5 iterate 2v+1 times then use the D blank boundary rule. Thus:
```
F(P(6u)L,11 W) -> F(L,11 b^(2u-1) a b W),   6u+2
F(P(6v+5),11 W) -> A(P(5),b^(2v) a b W),    35+6v.
```
By induction the full F sweep outputs
```
A(P(5), b^(2v) a b [b^(2uk-1) a b] ... [b^(2u1-1) a b] W).
```
For W=aa or W=b^3 aa, this lies in N: the internal merged b-runs are positive even, the final merged b-run is respectively 1 or 4.

## Closure, including the exceptional odd prefix

For every member of the section family, there is a positive finite defined path back into the family.

1. If a C block is present at the front and its exponent exceeds 1, use the bb rule to decrease its exponent by 2 and increase the top P packet length by 6. Otherwise use the bac rule to push P(6) and remove the block. The grammar remains valid.
2. With no C block, if the right is empty, the twelve-step blank identity followed by the F sweep with W=aa returns to N.
3. For N or S with at least two leading b tokens, the bb rule preserves the respective parity and grammar. Thus for N it suffices to handle N0, and for S a single leading b.
4. For N0=aa, the two-step A-to-D rule reaches D(L,1 b); the D sweep returns a nonempty C prefix. Otherwise N0 starts a b^m, where either m is positive even and the remaining suffix after b^m lies in N0, or m=1 and that suffix is aa. Use A(L,010 T)->D(L,100 T) with T=01 W and W the suffix after the first b. In the first D pop, the output is either D(L',1 b^(2u) a^3 W) or, if already at the bottom, A(P(5),b^(2v+1) a^3 W). In the former case the remaining D sweep prepends a C prefix to b^(2u-1) a^3 W. In both cases the residual odd prefix followed by a^3 W lies in S: for m even, W starts a positive odd b-run followed by N0; for m=1, W=aa.
5. For S with a single leading b, the nonterminal case is b a^3 b^m N0, m positive odd. Let W=b^(m-1)N0. The four-step A-to-D rule followed by three eight-step D right extensions reaches D(P(8)L,01W). The four-step D pop setup followed by two three-step cycles gives D(L,1 b^2 ac W). This is D(L,1 b C(1) W). The full D sweep returns a C prefix followed by C(1) W, with W in N. The initial local path costs 38.
6. The terminal S case is b a^5 followed by blanks. The four-step A-to-D rule followed by five eight-step D right extensions (the last reads the first implicit blank) reaches D(P(12)L,blank). The four-step D pop setup, three three-step cycles, and one-step D-to-F rule give F(L,11 b^3 aa), at cost 58. The F sweep returns to N.

Every possible section member is covered. No transition in the kernels queries the missing A1. Induction concatenates arbitrarily many positive-length paths from the exact 74-step seed; consequently no finite primitive time can be the first A1 query. The nonhalting conclusion holds for every completion of this literal.

## Scope

This closes one literal mathematically, not the complete Raw30/ZeroRE/1RD Cover or BB(6). The invariant was discovered by next-section experimentation, but the proof uses the arbitrary-tail identities and unbounded packet inductions above. Kernel checking of the literal transitions is independent of the finite grammar search. Lean source replay and parent integration remain to be done.
