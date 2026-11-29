# Moving-target inverse cylinders: all-Far-count predecessor sparsity

Agent 31, 2026-11-29. New paper proof; not yet Lean-checked. Uses the exact
counter relation in ../agent31-f321-bulk/SourceCounter.lean, the authentic
positive-time Phase6 invariant, and the dangerous-anchor family from
ArbitraryFar.md / ../agent31-f321-bulk/HighFarRootTargets.lean.
No claim of global F321 nonhalting or exact BB(6).

## Setting

For k>=0 write m=24k+21, P=2^m, and let the dangerous anchor R obey
7R+168k+190=2^(m+6). Every non-Equal step producing (R,1) has the same
first input counter A=(16P-42k-58)/7, since R=4A+6.
This is an even positive integer (m is a multiple of 3).
Its second input counter is D=3A+1-2s with 0<=s<=A. Far-to-one is s=0;
MiddleOdd is s>0. The authentic positive-time Phase6 invariant forces
s=0 mod 3 (A is even, D must be 1 mod 6). The Equal case is addressed
in the existing root-target analysis, not here.

Use shifted coordinates X=a+d+5, U=a+2, V=d+3, X=U+V. Forward H and F:
H: (X,V)->(X+1,2V);
F: (X,V)->(X+6,4V-3X+6).
Their inverse equations are
H: X' = X-1, V'=V/2, U'=U+V/2-1;
F: X' = X-6, U'=U/4, V'=V+3(U/4-2).

## Theorem 1: exact guarded inverse cylinder criterion

Choose even L, 2<=L<=m-3. Enumerate every reverse word w whose weighted
length p first crosses L, giving weight 1 to H and 2 to F. Thus p=L or
L+1. Every such word defines a profile (p,S,u,v,z), starting with
(0,0,3,4,1). Append reverse letters using
  H: (p+1,S+1,u,v,z)
  F: (p+2,S+6,u+12*2^p,v-(3S+6)*2^p,z+3*2^p).
Then a word describes an integral guarded inverse suffix with every
state satisfying Phase6 iff
  21*u*k + 7*z*s = (7*v-58*u)/2 (mod 2^L).
In particular every actually reached non-Equal producing state has
some word satisfying this congruence. There is no assumption about
the length or Far count of the entire feeder.

Proof. Initially X=4A+6-2s, V=3A+4-2s. Induction on inverse letters
gives X'=4A+6-2s-S, 2^p V'=u*A+v-2*z*s with precisely the displayed
updates; u is odd, v is even, and S=p mod 2. For all prefixes of
weighted length p<=L+1, both U and V are at least 2P/2^p>=8:
initially U=A+2>=2P because 2P>=42k+44, and V>=A+4. Each inverse H
halves V and does not decrease U; each inverse F quarters U and
does not decrease V, since U/4>=2 by the bound. This induction holds
over rational coordinates as well. Consequently the entire word,
if integral, has nonnegative counters; inverse H satisfies its
source guard, and inverse F satisfies d_prev>=3*a_prev+1 and
a_prev<d_prev. There are no small-second outputs and no seed in
this window. An actual source path to the target must therefore
extend backward until it crosses L, with only H and F.

The endpoint X has parity p. Phase6 expressed in (X,V) says:
X even requires V even with V=1 mod 3; X odd requires V=2 mod 3
(with either parity). Initially V=1 mod 3 by s=0 mod 3. Along the
rational inverse equations, reducing modulo 3 is legitimate since
all denominators are powers of 2; H multiplies V by 2 mod 3 and
F preserves it. Thus the endpoint automatically has the required
mod-3 value. For p=L (even) the remaining requirement is integral
even V; for p=L+1 (odd) it is integral V. Both are exactly
2^(L+1) | (u*A+v-2*z*s).
Multiplying by 7, substituting 7A=16P-42k-58, and dividing by 2
gives the stated congruence (7 is odd and m+4>=L+1).
Conversely, this congruence gives the integral Phase6 endpoint.
The forward equations then recover all intermediate integral states,
and the existing forward Phase6 preservation theorem supplies
Phase6 throughout. The guard/positivity proof above proves that
this is a genuine source suffix, not just a congruence calculation.
QED.

This iff is about a finite backward window, NOT reachability from
(1,1). The target may still have no root ancestry.

## Corollary 2: density-zero Far-to-one parameters, even with arbitrary feeders

For each fixed offset s, u is odd, so each word allows exactly one
k residue modulo 2^L. The number of crossing words is F_(L+2)
(Fibonacci F_0=0,F_1=1): F_(L+1) end at weight L; F_L cross
from weight L-1 by a final F. Thus at most F_(L+2) k classes
are admissible for fixed s.

For k<=K take the smallest even L>=2 with 2^L>K. The small k
violating L<=24k+18 contribute O(log K) exceptions. All others
have at most one k in each residue. Let alpha=log_2(phi), where
phi=(1+sqrt(5))/2. The number of k<=K admitting a reached
Far-to-one producing state (s=0) is O(K^alpha), hence density zero.
More generally the number admitting a producing state in the strip
0<=s<=k^beta is O(log K+K^(alpha+beta)) and is density zero for
0<=beta<1-alpha. The requirement s<=A can only reduce these counts.
This is an asymptotic theorem covering arbitrarily long feeders,
not a scan through a finite list of k.

## Corollary 3: exponentially sparse full second-counter roster at each k

Take L=m-3=24k+18 and M=2^L=P/8. Let f denote the number of
initial F's in a reverse word. A genuine inverse suffix divides
U=A+2 by 4^f, so 4^f divides A+2. By the target equation
v2(A+2)=v2(42k+44)=1+v2(21k+22).
Consequently f<=fmax=floor(v2(42k+44)/2). In particular 2f<L
because 42k+44<2^L. Every feasible word therefore starts with
F^f H before crossing. The count of such crossing words is
F_(L-2f+1) (the remaining threshold is L-2f-1; if this is zero,
the empty continuation count is F_2=1).

The first f inverse F updates give z=4^f, since
1+3*sum_(i=0)^(f-1)4^i=4^f. All later F contributions have
weight at least 2f+1, hence v2(z)=2f. The congruence for a fixed
k therefore has either no s solution or one residue class modulo
M/4^f. Adding s=0 mod 3 yields one residue class modulo 3M/4^f.
With A<128M/7, the number of offsets in [0,A] per class is at
most floor(A*4^f/(3M))+1 <= 7*4^f.

The complete candidate roster for D thus has cardinality at most
  7 * sum_(f=0)^fmax 4^f F_(L-2f+1)
  = O((k+1)^(1-alpha) * phi^L).
For the last estimate use F_n=O(phi^n), the geometric sum with
ratio 4/phi^2>1, and 4^fmax<=42k+44. Since A=Theta(2^L), the
fraction of the full D strip covered is
O((k+1)^(1-alpha)*(phi/2)^L), exponentially small in k.

The progressions are an exact representation of the finite-window
feasible D roster, not just a cardinality bound, and apply without
a bound on the forward feeder's number of Far letters. Smaller L
also provide exact finite-window filters with cheaper enumeration.
The exponential enumeration cost in L is NOT removed by this result.

## Next research step

Use the progression representation as a backward candidate filter
in the moving-target window, and intersect it with independently
proved root-specific forward/anchor restrictions. The residual
sparse parameters still require exclusion; density zero alone
does not prove the root avoids them. A successful root-specific
exclusion would advance the conditional upper-bound interface.

## Theorem 4: polynomial-state membership without the astronomical target

There is an exact alternative to enumerating crossing words. For fixed
k,s,L as above, start a virtual positive-integer system at
  x=42k+44, y=126k+146+14s, p=0, S=0.
Use two inverse letters:
  H: if 2|y, then (x,y,p,S)->(x+y/2+7,y/2,p+1,S+1).
  F: if 4|x, then (x,y,p,S)->(x/4,y+3x/4+42,p+2,S+6).
Reject states having even p and odd y. Accept on reaching p>=L.
This accepts iff the original target has a guarded Phase6 inverse
suffix crossing L. In particular rejection excludes the actual
root's producing state, without any bound on its forward history.

Proof: let B=2^(m+4). Initially 7U=B-x, 7V=3B-y. Evolve the B
coefficients by the homogeneous part of the inverse equations and
evolve x,y by the displayed affine maps. After weighted depth p, the
B coefficients have denominator dividing 2^p. For p<=L+1<=m-2
their B multiples are even integers. Since the original rational
coordinates have dyadic denominators and 7 is odd, their integrality
is equivalent to integrality of the virtual coordinates. Their
parities agree with the virtual coordinates. The required mod-3
Phase6 condition follows as before, and at even p the parity
condition is exactly even y. The guard/positivity barrier of
Theorem 1 applies to every such inverse word. The virtual system
is therefore exact up to the crossing, both directions.

Now x+y=N+7S, where N=168k+190+14s, and p<=S<=3p. The virtual
coordinates remain positive. The continuation depends only on
x,y and the parity of p, which equals the parity of S. Thus if
two paths give the same state (x,S), keep only the larger p:
it can follow every continuation of the smaller p and reaches
the threshold at least as soon. Process S in increasing order,
with one map x -> maximum p per layer. H advances S by 1 and F
by 6, so only seven layers need be kept. Before acceptance,
S<=3(L-1). Each layer has at most N+21L possible values of x.
This yields O(L*(N+L)) state updates and O(N+L) stored states.
All integer sizes are O(log(N+L)) bits. At maximal depth
L=24k+18 the state bound is O((k+1)*(k+s+1)); FarOne membership
is therefore polynomial in the numeric parameter k, rather than
exponential in k or requiring a representation of 2^(24k+25).

Implementation: moving_target_virtual.cjs (exact BigInt arithmetic).
The caller must supply s in [0,A(k)] divisible by 3; the CLI checks
this bound with a bit-length/power-of-two test. The exported function
does not construct A. The seven-layer dynamic program was compared
with independent literal actual-counter inverse DFS on 5,400
(k,s,L) cases, including strip endpoints, with no mismatches.
For an illustrative independent finite application, running the
virtual check at maximal L for each 0<=k<=100000 and s=0 rejected
all 100001 cases, with 560848 total processed states. Maximum
visited weight over this range was 51 (at k=14054). Reproduce:
    const {virtual}=require('./moving_target_virtual.cjs');
    for(let k=0n;k<=100000n;k++)
      if(virtual(k,0n,24n*k+18n).ok) throw Error(String(k));
This is a new exact local-predecessor exclusion of the FarOne
branch across that range (computational, not Lean-certified); it
does NOT exclude the MiddleOdd branch, prove the full root avoids
these anchors, or establish an all-k cutoff. In particular do not
extrapolate the observed small inverse depths. The new finite
virtual system is a candidate for a separate uniform termination
argument, which would be stronger than the density-zero theorem.
