# Row 60: unbounded nonhalting via a modular one-stack transformer

Exact literal `1RB1LE1RC0RB0RD1RE1LB0RF1LA0LE---1RA` (F0 hole), frozen OneRE/1LA row 60. **Original-source Lean theorem and exact weighted receiving leaf accepted.** All 25 completions are covered by the argument because no F0 query occurs. The isolated receiving Cover is accepted; no parent Cover or global decrement is claimed. Row 39 remains separate.

## 1. Physical section and exact kernels

Use nearest-first words L (left, excluding head), R (right, including head). Left packets Z=00, C=01, T=100, U=101, V=1100; missing left packets are Z. Right blocks (g,n) mean 0^g 1^(2n), g,n positive, with an infinite zero tail. Write W for a list of blocks. A(m,L,W) denotes state A with right 0 1^m enc(W); S(p,L,W) denotes the same physical state with right 1^(2p) enc(W), p>=1. The actual blank run reaches A(5,[],[(1,1),(1,1)]) after 64 primitive transitions.

S consumes one left packet. C increments p (cost 2), U resets p to 1 and prepends (1,p) (cost 3), Z produces A(2p+1,Ltail,W) (cost 2); T and V produce A(1,Ltail,W') with respectively (1,p) and (2,p) prepended, at cost 3 and 4.

For an A input with even m require L begins T. For m>=2 define F(m,L)=0^(m-2)1 L: for odd m this is Z^((m-3)/2) C L, for even m and L=T Ltail it is Z^((m-2)/2) V Ltail. Let G(1,L)=U L, G(m,L)=T F(m,L) for m>=2. Thus G is 1 0^m 1 L.

1. g=1, m>0: consume one pair of the leading right run. If n>1 prepend (3,n-1) to the tail; if n=1 add 3 to the next gap (or leave empty). Call this W'. At cost m+7 return S(1,L,W') for m=1, or A(1,F(m,L),W') otherwise.
2. g=2, m>0, n>1: return A(1,G(m,L), (1,n-1)::Wtail), cost m+8. For n=1 first form L'=T G(m,L); if Wtail begins (1,k) return A(2k,L',rest), if it begins (h,k) with h>1 return A(0,L',(h-1,k)::rest), and if empty return A(0,L',[]), cost m+5.
3. g>=4 or empty: define (p,W')=(1+n,Wtail) if g=4; (1,(g-4,n)::Wtail) if g>4; (1,[]) if empty. For m>=2 return A(1,F(m,L),(2,p)::W'), cost m+11. For m=1 return S(1,L,(2,p)::W'), cost m+11. For m=0 and L=T Ltail return A(1,Ltail,(4,p)::W'), cost m+13.

The derivation is direct from A0/B1^m/B0 (m+2 steps), then C1/E1 sweep for g=1, C0/D1/F1 for g=2, or C0/D0/B0/C1/E0 for g>=4. Each rule uses only defined entries and preserves the physical tape, including arbitrary uninspected tails. g=3, even m without a leading T, and m=0 with g<=2 are excluded by the proof below, not declared to halt.

## 2. A four-phase right-word language with five block types

For phase s modulo 9, D_s accepts the empty list. A nonempty list (g,n)::W, g>0, is in D_s exactly when (r,n)=((g-s) mod 9,n) appears in the following table and W belongs to the indicated next phase:

| (r,n) | next phase |
|---|---:|
| (1,1) | 6 |
| (2,1) | 5 |
| (2,2) | 3 |
| (4,1) | 3 |
| (5,2) | 0 |

Only phases 0,3,5,6 are needed for D_0 and its tails; the table uses five block types. Define sh_d(W) to change only the first gap by d (empty remains empty). Whenever positive, sh_d maps D_s to D_(s+d). In particular D_0 heads are exactly g=1,2,4,5 or >=10 with the permitted residue and n. A D_6 head is either (1,1), (2,2), or g>=7; a D_5 head is either (1,2) or g>=6; a D_3 head has g>=4. These facts follow immediately from the five types.

## 3. Total P and its second iterate J

Let colon mean prepend and juxtaposition concatenate, e.g. a b W. Put a=(1,1), b=(2,2), c=(2,1), d=(1,2), e=(4,1), f=(5,2).

The following table **defines J by structural recursion on list length** and P using J. R or S on the right is the indicated suffix, and h is its first gap. Every J call in either column has strictly shorter list length than the input W, even when a gap is shifted. The shifts are positive by the phase bounds above.

| input W in D_0 | P(W) | J(W) |
|---|---|---|
| empty | a b | c d |
| a, then empty | c | f |
| a a S | b S | sh_6(S) |
| a b S | c d S | e sh_3(J(S)) |
| a R, h>=7 | c sh_-1(R) | f sh_-6(R) |
| b, then empty | empty | a b |
| b R, nonempty | sh_6(R) | a b sh_-3(R) |
| e, then empty | a | c |
| e R, nonempty | a sh_3(R) | c sh_2(R) |
| f R | a a sh_3(J(R)) | b sh_3(J(R)) |
| first gap >=10 | a b sh_-9(W) | c d sh_-9(W) |
| c, then empty | f | a a sh_3(J(empty)) |
| c d S | e sh_3(J(S)) | a sh_6(J(S)) |
| c R, h>=6 | f sh_-5(R) | a a sh_3(J(sh_-5(R))) |

By induction on length, both columns return D_0 words: use the table of next phases, the shift identity, and the induction hypothesis for each J call. For instance a b W and c d W both accept exactly D_0 tails, a a W and b W accept D_3 tails, and e W accepts D_3 tails. The explicit two-step substitution of each P column into the P column gives its J column, hence J(W)=P(P(W)). This is not circular recursion: J is defined first using only shorter lists, and then P is defined using J.

One additional property needed for physical induction: the only P cases requiring a J call are f R and c d S; their arguments are R or S. When the input is P(W), those cases can arise only from the rows a b S, c alone, or c R with h>=6. Their required arguments are respectively S, empty, and sh_-5(R), all shorter than the original W. The other rows produce a P-input whose physical realization needs no recursive call. In particular P(empty)=a b requires none.

## 4. Physical realization, without circular recursion

Write an arrow for a finite positive sequence of defined primitive instructions. Define two assertions:
- H(W): for every m>=2 and L satisfying the even-m guard, A(m,L,W) -> S(1,F(m,L),P(W)).
- E(W): for arbitrary L, A(4,T L,W) -> S(1,L,a sh_3(J(W))).

We prove H(W), H(P(W)), and E(W) by strong induction on |W| for W in D_0. Only E on strictly shorter words is needed in the following derivation of H.

First note the exact helper for A(1,K,c R). The initial g=2,n=1 rule creates A even with T U K. If R is empty or starts at gap h>=6, the m=0 rule removes T and gives A(1,U K,e sh_-5(R)) (for empty the suffix is empty). The g=4 rule gives S(1,U K,b sh_-5(R)), and the U rule yields S(1,K,a b sh_-5(R)). If R=d S, the initial even state is A(4,T U K,S); E(S) yields S(1,U K,a sh_3(J(S))), and U yields S(1,K,a a sh_3(J(S))). In all cases the helper uses defined moves. Also A(1,K,b R) -> S(1,K,a sh_3(R)) by the g=2,n=2 rule, the g=1,n=1 rule, and U.

Now let m>=2 and K=F(m,L).
- W empty: first rule for empty produces A(1,K,c); helper gives S(1,K,a b).
- W=a R: first rule gives A(1,K,sh_3(R)); if R empty, the empty rule gives c. If R starts a, g becomes 4 and produces b followed by its tail. Otherwise g>=5 and the rule gives c sh_-1(R). These are exactly the first three nonempty a cases.
- W=b R: first g=2,n=2 rule gives A(1,T K,a R). The g=1 rule gives S(1,T K,sh_3(R)), T gives A(1,K,a sh_3(R)), and g=1 gives S(1,K,sh_6(R)).
- W=e R: first g=4 rule gives A(1,K,b R); apply the b helper.
- W=f R: first g>=4 rule gives A(1,K,c d R); the c helper uses E(R), shorter than W, and gives a a sh_3(J(R)).
- g>=10: first rule gives A(1,K,c sh_-4(W)), whose shifted head is >=6; c helper gives a b sh_-9(W).
- W=c R: first rule produces even A with T T K. If R is empty or h>=6, the m=0 rule and g=4 rule yield S(1,T K,b sh_-5(R)); if R=d S, E(S) yields S(1,T K,a sh_3(J(S))). The final T and g=1 rules shift this right word by 3. This gives f sh_-5(R) or e sh_3(J(S)) as required.

This proves H(W) using the induction hypotheses E on smaller arguments only. The identical derivation proves H(P(W)) because the last paragraph of section 3 checks that its required E arguments are also shorter than W.

Finally A(4,T L,W) by H(W) reaches S(1,Z V L,P(W)). Z gives A(3,V L,P(W)), and H(P(W)) gives S(1,C V L,J(W)). C gives S(2,V L,J(W)), V gives A(1,L,b J(W)), and the b helper gives S(1,L,a sh_3(J(W))). This is E(W). The strong induction is complete, including empty W; no invocation of E at the same or greater length is used.

## 5. All-time root closure

For every k>=1, arbitrary left suffix L, and W in D_0,
```
A(2k+1,L,W) -> S(k+1,L,P^(2^(k-1))(W)).
```
Proof by induction on k: H(W) gives S(1,Z^(k-1) C L,P(W)). Each Z is consumed by the S rule followed by the induction hypothesis at j=1,...,k-1, which raises p from j to j+1 and applies P another 2^(j-1) times. C finally raises p by one. The total exponent is 1+sum_{j=1}^{k-1}2^(j-1)=2^(k-1), with the empty sum valid at k=1. All intermediate right words remain D_0 by section 3.

The exact blank seed has k=2, L empty, W=a a in D_0. After the above positive return, S consumes an implicit blank Z and reaches A(2k+3,[],P^(2^(k-1))(W)). Therefore k increases indefinitely, and every section return is finite and positive using only defined moves. There are arbitrarily long compatible blank-start runs, excluding halting for every filling of F0. No claim about the other 1LA leaves or the global Cover count follows until receiver integration.

## 6. Evidence and proof status

Discovery used one million packet steps, 16 empty-left sections up to m=35, and 272 matching primitive A0 sections. The P/J identities and grammar were checked on 131070 distinct exact encountered P inputs. Those finite checks motivated the proof but are not its logical basis. The finite grammar, structural J definition, and strong induction above supply the unbounded argument. Original-source Lean translation `Raw30OneREOneLAR60.lean`, theorem `BB6.Agent32Raw30OneREOneLAR60.never`, accepted in [run 47850976677](https://github.com/FlareZ123/bb6/actions/runs/47850976677), source `a706ba68d6534f205b023e06638efcfbbb54602c`, artifact `16071679376`, ZIP SHA256 `226ab4fc1cf7ad2745ba289c6317bb406aa23c0f03122e061a31dab19ad6f2df`. The exact weighted leaf adapter imports that pinned proof, checks the table and proves the row-60 Cover in [run 47851461560](https://github.com/FlareZ123/bb6/actions/runs/47851461560), source `d3799d526ad42503821245d044b0ca7dd4dd5e10`, group 11 artifact `16073639772`, ZIP SHA256 `db9f478ea0823fb5598d1725a2571a3d54ba43ea840cf138c5f19b8d0744f9c8`. No parent join is claimed. 
