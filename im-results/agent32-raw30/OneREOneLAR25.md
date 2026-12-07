# OneRE / 1LA row 25: counted triple-block hydra invariant

## Statement and status

Frozen discovery row 25 of [1LA.json](discovery-onere-47467721478/1LA.json) is exactly
`1RB0LC1RC0LB0RD1RE1LB---1LA1RF1RD0RC`.
Only D1 is unassigned. **Every completion is nonhalting from the blank tape.**
**Original-source Lean theorem accepted**: `BB6.Agent32Raw30OneREOneLAR25.never`, [source b18d947](https://github.com/FlareZ123/bb6/commit/b18d9476524c183fd3dd1192433a56e05e0b41f6), [successful CI 47755378611](https://github.com/FlareZ123/bb6/actions/runs/47755378611), [artifact 16032175642](https://github.com/FlareZ123/bb6/actions/runs/47755378611/artifacts/16032175642), ZIP SHA-256 `ece1f0fd82ce145196a00b29a33743ca30158fc0414453d3dea09cc3d0e5c5b1`. The gate requires the exact theorem with standard axioms only. [Lean formalization](Raw30OneREOneLAR25.lean) proves all five clocks, rank descent, pending-J clearance and unbounded blank-root prefixes with untrimmed zipper words. The separate implicit-blank kernel avoids an unproved trailing-zero normalization. The executable regression is supplementary; the all-time theorem, not sampling, excludes all 25 D1 completions. A complete receiving 1LA Cover is still outstanding.

## Primitive kernels

Use F(L,R) for state F with nearest-first left word L and right word R including
the scanned cell. The implicit extension of either word is zero. Juxtaposition
concatenates words; superscripts repeat them. For opaque tails X,Y:

* F(X,111Y) -> F(110X,Y), clock 3.
* F(X,110Y) -> F(111X,Y), clock 9.
* F(X,1000Y) -> F(111X,1Y), clock 15.

All three are finite local transition checks; no restriction on the tails is
needed. For a>=2, b>=0, the longer kernel is

    F(1^a 0 1^b 0 X, 00Y)
      -> F(111X, 1^(b+2) 0^(a-2) 1Y), clock a+3b+21.

To prove this, the first two moves F0,D0 enter B on a one. B1 erases exactly
a+1 ones moving left. The next five moves B0,C0,D0,B0,C1 enter E with
left 111 1^b 0 X and right 0^(a-1) 1Y, after a+8 moves in total.
For any d>=1, E(1^d 0 X,0R) returns to F(111X,1^(d-1)R)
in 3d+4 moves: E0,A1,C1 reduce d by one when d>=2, and the final
seven moves E0,A1,C0,D0,B0,C1,E1 establish d=1. The preceding E has
d=b+3, so its return costs 3b+13. All steps are moving instructions,
including D0 but never D1. These arguments also apply when the final
separator is an implicit blank.

## Counted return system

For compactness use the triple-block symbols A=111, M=110, Z=000, J=001.
The letters here denote tape blocks, not machine states. At a selected F0
section the left word is

    A^p M A^q M ... M A^r

with at least one M and final exponent r>=1. Represent it by (p,v),
where v is the nonempty list of exponents following the first M,
ending in r. The right word is either blank, or Z^k J followed by blanks
(k>=0). Define the list rewrite for length(v)>=2,

    H(q::c::S) = 0^q ++ (c+1)::S.

Here 0^q is a list of q *integer zeros*, not tape blocks. The complete
selected-section transformations are:

| Input | Output | Primitive clock |
| --- | --- | ---: |
| (p,q::c::S), blank | (p+1,H(v)), blank | 18p+12q+41 |
| (p,q::c::S), Z^(k+1)J | (p+1,H(v)), Z^k J | 18p+12q+41 |
| (p,q::c::S), J | (0,p::H(v)), blank | 18p+12q+35 |
| (0,[r]), blank | (0,0^r ++ [1]), blank | 12r+26 |
| (p,[r]), blank, p>0 | (1,0^(r-1) ++ [1]), Z^(p-1) J | 3p+12r+32 |

These are exact, not conjectural. For the first three rows use the long
kernel with a=3p+2,b=3q+2; its clock is 3p+9q+29. Let S' be the actual
left suffix after the second M. The new left is A S'. Let z be the third
bit of the input right block, with R' the remaining right word. The new
right is

    A^(q+1) 1 0^(3p) 1 z R'.

For p=0 the suffix after A^(q+1) is 110 (z=0) or 111 (z=1).
For p>0 it is 100 Z^(p-1) 01z. Apply the 3-clock kernel q+1 times,
then the 15-clock kernel p times, then the 9-clock kernel (z=0) or
the 3-clock kernel (z=1). This gives respectively the left words
A^(p+1) M^(q+1) A S' and M A^p M^(q+1) A S', exactly the stated lists.

For the last two rows the right is blank and b=3r; the long kernel
costs 3p+9r+23 and leaves left A, right 1^(3r+2)0^(3p)1 followed by blanks.
If p=0, apply the 3-clock kernel r+1 times. Otherwise the right is
A^r 110 Z^(p-1) J, so apply it r times and then the 9-clock kernel.
This proves the two bottom rules, including the first time a pending J
is created.

## Binary rank and all-time closure

For a nonempty integer list v=[a_1,...,a_l] whose last entry is >=1, put

    W(v) = sum(a_i) + l - 1
    C(v) = sum_{i=1}^{l-1} 2^(sum_{j=1}^i (a_j+1)-1).

The empty sum for a singleton is zero. On every H step the final entry
remains positive and W is unchanged. The rank C decreases by exactly one:
the old first term 2^q is replaced by the q terms 1,2,...,2^(q-1),
whose sum is 2^q-1. Every subsequent exponent is unchanged because
the prefix weight q+1+c+1 is preserved. Thus H terminates after precisely
C(v) steps at singleton [W(v)]. The exponents in C are distinct
nonnegative integers at most W(v)-2, since the final entry is positive.
Consequently

    C(v) <= 2^(W(v)-1)-1.

In particular C(0^(r-1) ++ [1])=2^(r-1)-1 and W=r.

Consider only **blank-right bottom sections**, (p,[r]), and impose

    r>=1, 0<=p<=2^(r-1)-1.

The exact blank-start primitive replay reaches F(M A,blank) after 25
steps, i.e. (0,[1]), so the domain is inhabited by the authentic root.

* If p=0, use the fourth return rule. The new list has rank C and
  top exponent 0. Perform precisely C blank H returns until singleton
  [r'], where r'=W. The new top is p'=C, hence the binary bound holds.
* If p>0, use the fifth rule. The new list has initial rank
  T=2^(r-1)-1>=p, and top exponent 1. Perform p-1 H returns with
  leading Z; each is legal because rank is still positive.
  At that point the right starts J and the rank is T-(p-1)>=1:
  **there are still at least two M blocks**, so the third rule is
  legal. It removes the J and resets the top to 0 with list
  p::H(v_current). Its final entry is positive. Perform its C blank
  H returns to singleton [r']; again p'=C<=2^(r'-1)-1.

Every bottom-to-bottom composition has positive finite primitive clock,
and every constituent return has been derived from moving instructions
only. By induction the authentic blank run has arbitrarily long
defined prefixes avoiding D1. Every completion agrees with all these
prefixes, including a completion assigning halt at D1. This establishes
nonhalting for the whole exact one-hole cylinder. No claim follows for
other residual literals, the full 1LA child, Raw30 parent or global
Canonical35 roster until their corresponding Covers are accepted.

## Reproduction

Run `node OneREOneLAR25.js`. The finite checks exercise the exact
primitive seed, the five return rules (including arbitrary additional
left run blocks), and the list-rank identities. The mathematical
proof above, rather than finite replay depth, supplies all-time closure.
