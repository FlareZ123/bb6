# Row 60: exact packet reduction toward an unbounded return proof

Literal `1RB1LE1RC0RB0RD1RE1LB0RF1LA0LE---1RA` (F0 hole), frozen OneRE/1LA row 60. This is a new exact section reduction, not a nonhalting or Cover theorem. The remaining obligation is to show that the authentic packet orbit never leaves the guarded domain.

## Encoding and authentic root

Use nearest-first words L (left, excluding head), R (right, including head). Left packets Z=00, C=01, T=100, U=101, V=1100; missing left packets are Z. Right blocks (g,n) mean 0^g 1^(2n), g,n positive, with an infinite zero tail. Write W for a list of blocks. A(m,L,W) denotes state A with right 0 1^m enc(W); S(p,L,W) denotes the same physical state with right 1^(2p) enc(W), p>=1. The actual blank run reaches A(5,[],[(1,1),(1,1)]) after 64 primitive transitions.

## Exact positive return rules

S consumes one left packet. C increments p (cost 2), U resets p to 1 and prepends (1,p) (cost 3), Z produces A(2p+1,Ltail,W) (cost 2); T and V produce A(1,Ltail,W') with respectively (1,p) and (2,p) prepended, at cost 3 and 4.

For an A input with even m require L begins T. For m>=2 define F(m,L)=0^(m-2)1 L: for odd m this is Z^((m-3)/2) C L, for even m and L=T Ltail it is Z^((m-2)/2) V Ltail. Let G(1,L)=U L, G(m,L)=T F(m,L) for m>=2. Thus G is 1 0^m 1 L.

1. g=1, m>0: consume one pair of the leading right run. If n>1 prepend (3,n-1) to the tail; if n=1 add 3 to the next gap (or leave empty). Call this W'. At cost m+7 return S(1,L,W') for m=1, or A(1,F(m,L),W') otherwise.
2. g=2, m>0, n>1: return A(1,G(m,L), (1,n-1)::Wtail), cost m+8. For n=1 first form L'=T G(m,L); if Wtail begins (1,k) return A(2k,L',rest), if it begins (h,k) with h>1 return A(0,L',(h-1,k)::rest), and if empty return A(0,L',[]), cost m+5.
3. g>=4 or empty: define (p,W')=(1+n,Wtail) if g=4; (1,(g-4,n)::Wtail) if g>4; (1,[]) if empty. For m>=2 return A(1,F(m,L),(2,p)::W'), cost m+11. For m=1 return S(1,L,(2,p)::W'), cost m+11. For m=0 and L=T Ltail return A(1,Ltail,(4,p)::W'), cost m+13.

The derivation is direct from A0/B1^m/B0 (m+2 steps), then C1/E1 sweep for g=1, C0/D1/F1 for g=2, or C0/D0/B0/C1/E0 for g>=4. Each rule uses only defined entries and preserves the physical tape, including arbitrary uninspected tails. g=3, even m without a leading T, and m=0 with g<=2 are **uncovered cases**, not proven impossible and not asserted to halt. A g=1,n>1 return also gives g=3 and therefore needs a global exclusion.

## Finite evidence and next proof

Local exact packet evaluation from the seed completed one million positive returns without a guard failure. At successive empty-left A sections the leading m values were 5,7,...,35, with return indices 0,10,45,126,289,623,1284,2624,5282,10633,21286,42559,85182,170341,340742,681511. First 500 packet steps matched 272 primitive A0 sections. These observations are finite and do not establish nonhalting.

A promising proof direction: for odd m=2k+1, the section computation before reading an opaque left suffix appears to return to S(k+1,L,W') with unchanged L. The first A return pushes Z^(k-1) C for k>0 (plus T frames in g=2). Each S/Z return then invokes a lower-rank odd A subroutine, and the final S/C increments p. Seek a well-founded right-word transformer with a preserved domain, including the g=2,n=1 even-A branch. This would establish arbitrarily long authentic runs without enumerating exponentially many packets.

No original-source Lean check or parent Cover is claimed for this reduction yet. R39 remains separate.
