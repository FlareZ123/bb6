# Two last E2/B24 residual cylinders: queue growth

**Status:** exact mathematical derivation; source kernel acceptance tracked separately. The two tables are
`[8,25,11,24,17,13,11,3,2,21,6,2]` and
`[8,25,11,24,17,13,11,3,2,21,6,10]`. Each is missing A1, hence has 25 completions. No step below queries that hole. These are precisely the two null-recipe rows of e2b24-repair.json.

## Definitions

Use the repository's exact zipper conventions: q(l,r), l starts at the head and extends left, r starts one cell right and extends right, missing cells are zero. Concatenation is written by juxtaposition. Let X=01, Y=10, B(k)=X^(2k)1 for k>=1, W(P) be the concatenated B blocks of a positive integer list P, and F(P)=A(0 W(P) 0,empty).

The two authentic blank runs reach F([1,1]) at respectively 64 and 76 primitive moves. The only difference between the two machines is F1 (0RA versus 0RC); in the latter, two further moves C0/E0 perform the same net tape transformation as the former's return to A, on the return configurations used below. Write e=0 or 2 accordingly.

## Arbitrary-tail identities

For arbitrary untouched bit words L,R, the following are exact primitive run identities (not simulations of a single orbit). The optional right zero in P and Q may be implicit only when the remaining R is empty.

| identity | input | output | exact moves |
|---|---|---|---|
| P push | A(0 X^k 1 L,0 R) | A(L,Y^(k+1)1 R) | 2k+4 |
| Q pop | A(0 L,Y^u 11 0 R) | A(0 X^(u+1)1 L,R) | 2u+3+e |
| S skip | A(00 X^k 1 L,0 R), k>=1 | A(00 L,X^(k+1) R) | 4k+3+e |
| H bounce | A(0 L,Y^u1) | A(00 L,X^(u+1)) | 6u+7+e |
| T turn | A(00,01 R) | A(00,1011 R) | 6 |

Derivation of P: A0/B0 (2 moves) give C(1 X^k 1 L,1 R). Since 1 X^k = Y^k 1, use k copies of the arbitrary-tail C1/D0 identity C(Y L,R) -> C(L,Y R). Then C1/D1 give the stated output. With initially empty r the same two initial moves leave r=1.
 
For Q and H, A0 followed by the identity  Y^u1 = 1 X^u gives B(11 L,X^u tail), then u copies of the B1/F0 identity B(1 L,X R) -> B(1 X L,R). In Q, the remaining right tail is 10 R (or 1 with implicit blank); B1/F1 (plus e) finish the pop. In H, two more moves B1/F0 on implicit blanks yield B(001 X^u 1 L,empty). B0/C0/E1 give F(X^u1 L,001). Apply u copies of F0/B0/C0/E1, namely F(X L,00 R) -> F(L,00 Y R). F1 (plus e) gives A(00 L,0 Y^u1)=A(00 L,X^(u+1)).
 
For S, six initial moves A0/B0/C1/D0/C0/E1 give F(X^(k-1)1 L,00101 R). Apply k-1 copies of the same four-move F sweep; then F1 (plus e), and use 0Y^k1=X^(k+1). For T the six moves A0/B0/C1/D0/C0/E0 suffice. All identities use only fixed transitions, so induction in the indicated repetition count proves their unrestricted forms.

## Queue recurrence

Given F(a::xs), where a>=1, all entries of xs are positive and |xs|<=2a+1, the initial P push (with k=2a) reaches
A(W(xs)0,Y^(2a+1)1).

Maintain a phase with processed list P, remaining list xs, and reservoir parameter u:
A(0 W(P) tail(W(xs)0),Y^u1).
Initially P=[], u=2a+1. The identities imply:

* H bounce and S applied to all processed blocks (in their list order) give A(0 W(xs)0, X W(reverse P) X^u). Each S prepends one processed block to the right word, preserving the initial X. This is induction on P.
* If xs=b::ys and u>=1, P push for b gives A(W(ys)0,Y^(2b+1)11 W(reverse P) X^u). Pop Q processes b+1 followed by reverse P. More explicitly, for any nonempty block list K and trailing T beginning with 0 (or empty), popping successive blocks from tail(W(K)T) while left starts with 0 gives A(0 W(reverse K)L,tail T). This is induction on K using Q, since tail B(k)=Y^(2k-1)11. The updated phase is (P++[b+1],ys,u-1), using tail(X^u)=Y^(u-1)1.
* If xs=[], H and the S sequence instead leave A(00,X W(reverse P) X^u). T gives A(00,tail(B(1)W(reverse P)X^u)). Pop Q for [1]++reverse P gives A(0 W(P++[1])0,tail(X^u)). If u=0 this is F(P++[1]); otherwise it is the next empty-remaining phase with u decreased by 1. Induction on u therefore appends u+1 ones and returns to F.

Consequently there is an exact positive-cost return
F(a::xs) -> F(map (+1) xs ++ replicate (2a+2-|xs|) 1).
No assumption on unexecuted slots, no bounded simulation, and no heuristic detection are used. Only the finite seed requires a direct computation.

## Inductive nonhalting invariant

The list has length >=2, positive entries, ends at 1, and consecutive entries a,b satisfy b<=a<=b+1. Additionally length<=2*head+2. The seed [1,1] satisfies this invariant. If the head is a and the next entry b, the output head is b+1, its length is exactly 2a+2 <= 2(b+1)+2, and the appended suffix contains at least one 1 because |xs|<=2a+1. The incremented former tail ends at 2; appending ones preserves the adjacent condition. The output has length>=4. Thus the invariant is preserved indefinitely, with positive primitive duration for each return. This proves nonhalting for both entire missing-A1 cylinders, subject to source verification of the seed and bridge.

The purpose of the Lean port is to consume these two results in the existing E2/B24 conditional root without regenerating the already checked finite certificates.
