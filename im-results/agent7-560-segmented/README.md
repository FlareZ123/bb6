# #560: affine odd-return quotient of the segmented rules

Literal: `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA`.
Source: [upstream segmented certificate, pin 745c4e27](https://github.com/google-deepmind/cryptids/blob/745c4e27153c4f748f3304625e65228bec127145/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA.lean).
This is an arithmetic/algorithmic advance, not a Lean nonhalting theorem or blank-root verdict.

Use upstream modes AL,B0,CL,CL1,D0,D1, abbreviated a,b,C,c,D,d. Left
stack entries are natural zero-run lengths; right entries (z,o) encode
0^z 1^(o+2). P denotes (0,0), Q denotes (0,1).

## Two exact bulk identities

Write E(n,T)=C(n::T,[]). The authentic upstream initialization is
c([0],[]); the exact mode equations give E(2,[]) and then E(5,[]).

For every k>=0 and arbitrary finite T:

  E(2k+1,T) -> E(2,[0,0] ++ 1^(k+1) ++ T).

Here 1^j denotes a list of j copies of counter value 1, not raw tape bits.
Proof: CL's 2-decrement sweep builds P^k. Its one-case adds P and
enters D0 with left 1::T. D0 consumes all k+1 P's, prepending k+1
ones; D0 empty goes CL1, CL1 one goes D1, D1 empty goes AL with
right [(1,0)]. AL removes one from the leading 1 and prepends zero;
B0's z=1 case prepends zero, then consumes the two-one run.
This gives the claimed E(2,...), with no D1 positive-z case.

For every k>=0 and arbitrary T:

  E(2k,[0,0,1,1] ++ T) -> E(2k+6,[0,0] ++ T).

Proof: CL sweeps 2k, then CL zero goes AL with right Q::P^k.
AL consumes the two leading zeros and the first 1, so B0 has
left [0,0,1]++T and right (2,1)::P^k. B0 z=2 goes CL with
Q::P^k, CL zero enters AL with left [0,1]++T and right
Q::Q::P^k. AL consumes the zero and next 1, yielding B0 with
left [0,0]++T and right (1,1)::Q::P^k. B0 z=1 prepends a
zero, consumes both three-one runs and all k two-one runs,
giving the asserted result.

Consequently all repeated pairs of leading ones in an odd-root era
can be swept in one arithmetic step. This is the central new
acceleration; no finite cutoff on k is assumed.

## Uniform affine rays, not fitted extrapolation

`accelerate.js` implements the exact segmented equations with
run-length stacks and the second identity. `affine.js` instead
executes those same rules on an affine ray n=M*k+r for every k>=1,
with constant tail. Each stack value and repetition count is an
affine integer in k. Equality/inequality tests are accepted only
when proved uniform using the slope and value at k=1; division by
two is allowed only with even slope; multiplication requires a
constant operand. Adjacent runs merge only on exact affine equality.
A nonuniform or nonaffine operation refuses the class.

Thus a returned affine rule is valid on the entire input ray.
The procedure is a symbolic arithmetic checker, not an externally
verified Lean certificate. The exact source bridge remains the
upstream segmented theorem and the two algebraic identities above.

`check-prefix.js` starts at the authentic E(5,[]) and caches exact
ray rules for M=64. In the local JS execution environment, the first
1,000,000 odd-return epochs required 698 distinct ray rules, no
nonuniform-branch refusals and no halting or infinite sink. At
the final epoch the leading counter has 178,642 decimal digits
and tail [3]; maximum finite tail length observed was 5. This is a
finite prefix only, but it is checked by uniform symbolic rules
rather than guessed affine extrapolation.

Reproduce: node check-prefix.js 1000000.

## Obstruction to a residue-free tail invariant

If all odd leading counters are admitted at each new tail, the
tail graph from [] has a path to [0,1,0,0,0]. The checker supplies
the explicit sequence of tails by trying n=101,103,105,107 at
each edge. At the latter tail, n=103 reaches the halting branch.
Indeed the uniform symbolic check proves that every n=64k+39,
k>=1, with this tail reaches halt. This is a prepared configuration,
not the blank-root trajectory. The graph is an overapproximation:
one cannot splice arbitrary leading counters at different edges.

The resulting research question is to constrain the coupled affine
counter and tail evolution, not to prove a false residue-free
grammar invariant. No global roster reduction is claimed.

## A consistent prepared-root halting progression

The residue-free path is in fact realizable as a whole by a single infinite
arithmetic progression of prepared inputs. `prepared-halt.js` constructs
and then independently replays a sequence of 42 exact uniform affine-ray
rules. For every integer k>=1,

    E(8796093022208*k + 2893089970569, [])

halts. The modulus is 2^43. After 41 odd returns the leading counter is
145891985508683145612*k + 47984785858715315903, with tail
[0,1,0,0,0]; the 42nd era reaches the halting transition. Every edge
has a uniform input residue constraint, and the final replay checks that
the entire current affine ray is contained in the required class and
has parameter >=1. This is an actual family of halting prepared
configurations, not a splice of incompatible examples. It disproves
nonhalting for all large odd leading counters even with *empty* tail.
It does not imply that the single authentic root E(5,[]) halts, or
supply a bound on its eventual running time. No blank-root claim.

The 42-era depth is also **optimal among all prepared odd n>=65 with
empty tail**. The minimumDepth() checker exhausts all 32 odd residue
classes modulo 64 for each breadth-first tail state. It accepts only
uniform affine rules, and checks that returned counters are at least
their input throughout each ray. Thus no actual n>=65 can leave the
analyzed domain. No halting class occurs at depths 0 through 40; the
first occurs at depth 41 (42nd era), with the same tail as above.
The search examines 2,818 uniform classes across 93 discovered tails.
The explicit arithmetic progression attains this lower bound; the BFS
alone would be only an overapproximation. This is a finite exhaustive
arithmetic theorem, still not a blank-root verdict.

A faster exact search is in `chunk-search.js`: compose the affine
numerator/denominator maps within a block, consuming only the known low
bits of the full leading integer for branch choices. At the end of a
block reconstruct the full integer exactly. Monotonicity checks keep
n>=65. A deadline-limited local run completed 6,307,346 odd eras in
18 seconds, with 938 uniform ray classes, maximum tail length 5,
3,743,014-bit leading counter, tail [0], and leading residue 49 mod 64.
These are finite-prefix results; the exact number of eras is reproducible
by setting the CLI argument to 6307346 (without a deadline).

## Obstruction to fixed-modulus tail invariants on the authentic root

Let R=2893089970569 and H=2^43. The authentic odd-root orbit at
index 1,452,732 (zero-based from E(5,[])) has empty tail and
leading n congruent to 5040223394185 modulo H. Its bit length is
at least 861313. Thus v2(n-R)=21. This witness is obtained from
exact uniform affine rays and low-bit chunk composition, not a
heuristic residue extrapolation. Reproduce using

    node chunk-search.js 1452733 2048 probe

For every positive modulus m=2^v*u with u odd and v<=21, the
Chinese remainder theorem gives arbitrarily large k>=1 such that
H*k+R is congruent to this authentic n modulo m: the 2-primary
congruence is already satisfied, and H is invertible modulo u.
All of those prepared empty-tail configurations halt by the theorem
above. Therefore no inductive safe set specified solely by membership
of (n mod m, exact tail) can contain the authentic orbit and exclude
all halting configurations. This also rules out such an eventual
residue-tail invariant above any size threshold no greater than the
witness n (provided it covers the authentic witness). The argument
permits an arbitrary odd part u and as many as 21 bits of 2-primary
precision; it does not exclude finer or non-modular invariants.

## Complete minimum-depth prepared halting set

The exhaustive shortest-path composition in `all-minimal.js` strengthens
the previous single progression to an exact classification: for every odd
n>=65, E(n,[]) halts within 42 odd-return eras iff n modulo 2^43 is one of

    513678088585, 694066715017, 2893089970569,
    7110747855241, 7797942622601.

In each class the halting era is exactly 42. The checker discovers 94
abstract tails through the minimum depth, exhausts disjoint symbolic
residue rules (splitting M=4 into larger powers of two only when needed),
and retains all five shortest labeled paths. Any minimum-length halt
path must visit each tail at its BFS minimum depth: otherwise its shorter
abstract prefix would give an abstract halt before depth 42, excluded by
the exhaustive BFS. Compose the necessary and sufficient congruence at
each edge; all five paths are compatible, yield modulus 2^43, and the
positive representative of every resulting ray is already in the domain
of each uniform rule. This covers k>=0, not just k>=1. Thus the result is
both necessary and sufficient within the prepared domain, not merely
five examples. Reproduce with node all-minimal.js.

The final all-five probe extended the authentic prefix to 6,801,798 odd eras (945 uniform classes, 4,036,410-bit counter, tail [2], n mod64=3). No halt or shortest-path class match was found; the best 2-adic agreement remains 21. Reproduce: `node chunk-search.js 6801798 512 probe`. All five target residues share 6871947657 modulo 2^33, permitting the inexpensive early filter used in the final probe.
