# Third F03 residual: exact recursive segment proof using blank-tail dilation

**Source-accepted all-time nonhalting proof.** Literal
`1RB0LF1RC---0RD0RB1LE0RE0LA1LC0LC0LD` (B1 is the only hole).
This is the third entry of F03FiveGraft.remainingTables (first of the new F03ThreeGraft). Lean transport and the exact receiving two-obligation graft passed [CI run 47639345527](https://github.com/FlareZ123/bb6/actions/runs/47639345527).

## Exact primitive identities

Use nearest-first zipper, L includes head, R excludes it, trailing blank zeros implicit. A state is understood. For R=0Y:
```
100 X -> X,    R'=0100Y   (5)
101 X -> 10 X, R'=01Y     (7)
111 X -> 0 X,  R'=000Y    (4)
1100 X -> X,   R'=01000Y  (4)
11010 X -> 000 X,R'=000Y  (10)
11011 X -> B1 query (5 defined steps)
```
For A0 with L=0X the following are exact scan atoms:
```
R=000Y        -> L'=11 X, R'=01Y                 (5)
R=01000Y      -> L'=1011 X,R'=01Y                 (7)
R=00 1^n T    -> L'=0^(n+1)11 X,R'=T             (3n+2)
R=0100 1^n T  -> L'=0^(n+1)1011 X,R'=T           (3n+4)
```
where n>=1 and T begins zero or is blank. The two unbounded atoms follow by the repeated C0,D1,E1 loop (each extra one adds three steps, with E0 as the last exit). On blank padding the right word T may acquire a redundant zero, which can be ignored in physical tape semantics. The first two atoms remain valid with arbitrary untouched Y. With explicit empty blank tail use the same path and implicit read zeros.

The 111 and 11010 cases can immediately be followed by the A0 000 atom, giving respectively `111 X -> 11 X,R'=01Y` (9 steps), and `11010 X -> 1100 X,R'=01Y` (15 steps). In the second case follow by 1100 to get X with a new singleton followed by gap 3 and the incremented old first run. Grouped 10 cases increment the first right run j times and push a singleton followed by gap 2. Grouped 11 cases increment it j times using the 9-step 111 atom, then either push gap3 immediately (1100) or increment once more before the gap3 push (11010). No B1 is queried in any of these identities.

## Exact segment function

A right active segment starts 0 1^m and has previous emitted positive runs separated by two zeros, followed by either a three-zero delimiter or blank. Write B(n)=11 0^n. Let F=G_1, with finite inductive derivations:
```
G_1(0 X)                 = 1011 X
G_m(10 1^j 0 X)          = B(m+j) F(X)          j>=0
G_m(11 1^j 00 X)         = G_(m+j+1)(F(X))      j>=0
G_m(11 1^j 010 X)        = G_(m+j+2)(F(X))      j>=0
```
The alternative 11 1^j 011 is undefined. Prove by induction on finite derivations, exactly as F03PairNonhalt except for the changed scan: when the active first run is 1 and L starts 0, each gap2 right run n is consumed by the corresponding A0 scan atom, leaving 0^(n+1) before the accumulated left stack and another A0. The final gap3 or blank scan yields 11 followed by the n remaining zeros. Thus with previous runs in nearest-first order n_k,...,n_1, scanning gives B(n_1)...B(n_k)1011 X. A gap3 exit increments the older first run by one, and blank exit gives R=01. The grouped 10 rule adds m+j to the prior run list. The grouped 11 rules push a new segment with gap3, evaluate F(X), then resume the old segment at m+j+1 or m+j+2. The induction therefore gives exactly the chronological expansion of prior outputs followed by the G result, positive primitive cost, and the correct older right tail. In particular with no prior outputs and blank right end, an F derivation gives A(L=W,R=01) -> A(L=F(W),R=01).

The authentic blank orbit reaches A(L=11,R=01) after 5 steps. All required additional far-left zeroes below are blank padding, not written ones.

## Two dilation prefixes

Let P=110000 and D=1100011000. These exact finite framed identities follow directly from the G equations:
```
F(P X)            = P F(X)
F(D X)            = P 0010110 X
F(0010110 X)      = 1011010110 X
F(1011010110 X)   = D F(X)
```
The first and fourth identities are implications from any finite F(X) derivation; the middle two require no premise and inspect no bit of X. By induction on finite path length, if X has n defined F iterates then P X and D X each have at least n defined F iterates. For D concatenate the three identities, commuting the P prefix through the next two F evaluations. This actually gives three primitive F evaluations per one underlying evaluation, with an additional P prefix. Thus define normalized H as one F evaluation followed by stripping any leading P or D repeatedly. Any finite n-step H path gives at least n defined F iterates from its original word by backward induction, applying the two prefix liveness lemmas.

## Exact blank-tail cycle

Put S=0110001011. For arbitrary untouched suffix X, exact prefix evaluation proves
```
H^9(11 0^21 X) = S X
H^8(S 0^14 X) = S X.
```
Every step is a finite derivation, none queries X. The cycle consumes 14 explicit padding zeros: do NOT assert a fixed finite-list cycle. The table gives raw finite words at each of the 8 steps, with X appended throughout:
```
011000101100000000000000 -> 101111000101100000000000000
101111000101100000000000000 -> 010110101100000000000000
010110101100000000000000 -> 101110110101100000000000000
101110110101100000000000000 -> 001100010110000000
001100010110000000 -> 101101100010110000000
101101100010110000000 -> 00110000101100
00110000101100 -> 10110110000101100
10110110000101100 -> 0110001011
```
For any n choose a physically equivalent initial blank zipper supplying 21+14n zeros after the initial 11. The framed entrance and n cycles give 9+8n normalized steps, hence at least that many finite F derivations, and thus unbounded primitive blank-prefix lengths. This quantification over padding is rigorous because every such zipper embeds into the *same* original infinite blank configuration. No assumption of the limit of finite traces or of termination of G outside these derivations is used. Therefore the authentic machine never queries B1, and all compatible completions are nonhalting.

Formal proof: `F03ThirdCalc.lean` finite derivations, prefix dilation, and seed_live; `F03ThirdTransport.lean` exact scan and nested transport, padded_embed, never and cover; `F03TwoGraft.lean` exact receiving theorem and remaining_count=2. The padding family is indexed by desired path length and every member is proved to embed into the same blank configuration. Source-accepted in run 47639345527. No complete F03 or global decrement yet.
