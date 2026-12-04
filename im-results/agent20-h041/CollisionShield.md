# H041 isolated collision shield

This derives an exact local shield against terminal corruption. It extends [CollisionLifts.md](CollisionLifts.md) and [DirectDeficit.md](DirectDeficit.md). It is not yet a proof of an invariant for the actual orbit.

Notation: A=02, P=002, B=22, N(W)=F^c(W)=A^p U, D(W) the maximum prefix deficit. StripA(W) removes exactly the maximal leading A prefix. The following calculations use the literal F rewrite of RecursiveBudget.md.

## Double-B lift

For a gap e>=max(1,D(V)), with N(V)=A^p U in c calls,
```
N(B B A^e V) = B B A^e V                      if c=0,
             = A^(2c+1) B A^(e-c+1+p) U       if c>0.
```
In the second case the call count is 4c+2. Indeed the first call changes the two B pairs to P P and invokes F(V). Apply the even-collision lemma with a=0, b=e and V'=F(V). Its hypothesis follows from D(V')<=D(V)-1. This was independently checked for 2,295 finite words and admissible gaps.

## Shield theorem for a partially normalized separated layer

Let T=P A^g W, with g>=max(3,D(W)+3). For any actual budget j of T, put q=floor(j/4), d=j mod 4, Z=F^q(W), z=p(Z), V=StripA(Z), e=g-q+z. The separated-lift intermediate formulas give
```
d=0: StripA(F^j(T)) = P A^e V
d=1: StripA(F^j(T)) = 2 A^e V
d=2: StripA(F^j(T)) = P 2 A^(e-1) V
d=3: StripA(F^j(T)) = B A^(e-1) V.
```
Here e>=3 and e-2>=D(V). The second inequality follows from D(Z)<=D(W)-q and D(V)=D(Z)+z. Let H=2 B StripA(F^j(T)). In each case a short prefix-only rewrite restores even alignment:
```
d=0: H -> A^3 B A^(e+1) V       (6 F calls)
d=1: H = B B A^e V              (0 calls)
d=2: H -> A^7 B B A^(e-2) V     (14 calls)
d=3: H -> A^5 B B A^(e-2) V     (10 calls).
```
The finite identities, applicable to arbitrary suffixes because each call scans a zero-stop inside the displayed prefix, are
```
F^6 (222002)   = A^3 B A
F^14(222002202)= A^7 B B
F^10(2222202)  = A^5 B B.
```
Now use the separated B lift for d=0, or the double-B lift for d=1,2,3. In particular the result has exactly the same residual U as the normalization of W, with only an A/B prefix added and the displayed gap adjusted. No terminal digit is inspected or rewritten by this collision-resolution layer. All counts are explicit.

This theorem applies even if q=c(W), when V is already normal. An initial conjecture that d=0 propagates the collision indefinitely was false: 222002 normalizes to A^3 **B** A, not A^3 **2 B** A. The corrected four-case identities restore even alignment in every case. The test in shield_test.py compared 2,387 complete budget cases over separated P chains of depth 0..4 and three terminal cores; it checks both words and call counts.

## Consequence for an isolated odd internal collision

Consider P A^a P A^b V, with odd a=2l+1, 0<=l<=c(V), b>=max(1,D(V)+2). At the first deficit crossing, after 1+4(2a) F calls, its residual beyond a stable A^(1+4a) prefix is
```
2 P 2 A^(b-l-1) F^l(V).
```
Four more calls consume the two initial zeros, giving A^2 2 B A^(b-l-1) F^l(V). The six-call traversal identity consumes the g=b-l-1+p(F^l(V)) leading A pairs (g>=1), leaving
```
A^(3+4a+3g) 2 B StripA(F^l(V)).
```
If V has a separated layer P A^h W with h>=max(3,D(W)+3), the shield theorem restores alignment and preserves U from N(W). Thus **an isolated odd collision with two sufficiently separated following gaps cannot corrupt the terminal core**. The even internal collision preserves the tail directly, by CollisionLifts.md. The analogous even root collision is the same residual after the initial root conversion: for a=2l in 2 A^a F(P A^b V), first crossing is at 2a+1, leaving 2 P 2 A^(b-l-1) F^l(V) beyond A^(4a+2). The same shield applies.

The restriction is real. For the unshielded core V=C3=003, budgets l=0,1 produce respectively
```
N(2 B StripA(F^0(C3)))=A^3 B 03,
N(2 B StripA(F^1(C3)))=B 23.
```
For V=P0=0020, l=0,1,2,3 gives respectively A^3 B A 0, B B 0, A^3 B A, B B. In particular the last two are even all-pass and can lead to stop-one. These are exact terminal obstruction cases, not conjectural generic safety.

## Remaining step

Combine the shield with a quantitative invariant on the last gaps. A collision close to the tail or multiple interacting deficient gaps still require an analysis; the theorem does not prove that the authentic trajectory is indefinitely protected. It is an exact local result, not a Lean certificate, a weighted Cover, or a change to the Canonical37 frontier.
