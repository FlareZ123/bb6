# Exact one-dimensional floor-clock reduction of #424

**Status:** new arithmetic reduction of a source-accepted upstream
acceleration, not a blank-root verdict. The literal
`1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` is Racheline's #424.
It is present in the repository's 29 November 515-class roster. Its
source-accepted three-counter acceleration is
[upstream module at 745c4e27](https://github.com/google-deepmind/cryptids/blob/745c4e27153c4f748f3304625e65228bec127145/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_HHH1RE.lean)
(`is_valid_acceleration`, `isHalt_iff_acceleration`). Here we
derive a one-dimensional weighted itinerary, the exact competing-sink
partition, an injective monotone reset map with logarithmic inverse,
and a non-Presburger obstruction for the prepared-root halt set.

The kernel-checkable local arithmetic module is [FloorClock.lean](FloorClock.lean).
It reuses the published rule equations; it does not claim a new
independent original-source acceptance theorem. The executable
[clock.js](clock.js) below is a reproduction aid, not an unbounded
certificate by itself.

## 1. The quotient

Write the upstream pattern state as
`A(a,c,d)=0∞ 1^a A> (10)^c 1^(d+1) 0∞`.
The blank prefix enters A(2,0,1); Run(a) is an infinite rightward
writing sink. The ordinary macro removes two from a and adds one to
c until a=0 or 1. For a=0 the three reduced cases d=0,1,≥2 are
Halt, A(2c+1,0,0), A(2c+1,1,d−2).
For a=1 the reduced cases are:

- c even: d=0 gives Run(1), d=1 gives A(2,0,3c+6),
  otherwise A(3c+7,0,d−2).
- c odd: d=0 gives A(2,0,3c+4),
  otherwise A(3c+5,0,d−1).

Thus for input A(a,0,d) one reduced phase if a is odd, or two
if a is even and the first has a successor, gives the following
complete burst law (R(u) means A(2,0,u)):

| a | Boundary d cases | Interior successor |
|---|---|---|
| 4k | 0:H, 1:Run, 2:R(6k+7) | d≥3: A(6k+8,0,d−3) |
| 4k+1 | 0:Run, 1:R(6k+6) | d≥2: A(6k+7,0,d−2) |
| 4k+2 | 0:H, 1:R(6k+7), 2:Run, 3:R(6k+12) | d≥4: A(6k+13,0,d−4) |
| 4k+3 | 0:R(6k+7) | d≥1: A(6k+8,0,d−1) |

All burst paths are finite and nonempty. The interior
output a is either 2 modulo 6 (even) or 1 modulo 6 (odd).
In particular this invariant includes the restart a=2.

Let z≥6, e=z mod 2, and

    a = 3z−16+2e,
    B = d+e,
    z' = floor(3z/2),
    w(z) = 3−e.

The seed A(2,0,d) is exactly z=6, B=d.
The change of variable is bijective on the above invariant a≥2,
and a mod4 = z mod4. A direct check of the four burst laws gives:

    If B ≥ w(z)+e(z'), then (z,B) -> (z', B−w(z)).

Otherwise (with e(z)≤B) the burst terminates this era:
    
| z mod4 | Allowed terminal B | Outcome |
|---:|---|---|
| 0 | 0,1,2 | H, Run, R(3z'−17) |
| 1 | 1,2 | Run, R(3z'−15) |
| 2 | 0,1,2,3 | H, R(3z'−20), Run, R(3z'−15) |
| 3 | 1 | R(3z'−17) |

The three-counter dynamics of every prepared A(2,0,d) therefore
use a **single universal floor-3/2 sequence**, independent of d;
the fuel selects one boundary cell. This is exact, including the
small d cases and both sinks. Each burst is a composition of
upstream next steps, so a finite halt/run/reset is the actual
first outcome of that era, not an alternative accelerated path.

## 2. Disjoint terminal intervals and root map

Define universal sequences

    z_0=6, S_0=0,
    z_(n+1)=floor(3 z_n/2),
    S_(n+1)=S_n+3−e_n,
    e_n=z_n mod2,
    D_n=S_n+e_n.

The D_n are strictly increasing, because
D_(n+1)−D_n=3−2e_n+e_(n+1) ∈ {1,2,3,4}.
Since D_0=0 and D_n→∞, they partition Nat into half-open intervals
[D_n,D_(n+1)). By induction, an era of fuel d reaches its nth
interior configuration iff d≥D_n; its adjusted fuel there is
d−S_n. Thus the era ends at the unique n with
D_n≤d<D_(n+1), and the terminal table above decides it.

Equivalently, the terminal word indexed by the initial fuel d is
the concatenation of the following codewords, one for each
z_n mod4 (R records a restart; see the exact values in the table):

    0 -> H N R
    1 -> N R
    2 -> H R N R
    3 -> R

Here N means the infinite Run sink. All four codewords are
nonempty and prefix-free.

Let F be the partial function mapping restart-class fuel d to
its new fuel. The original blank machine starts at d=1. It halts
iff iteration of F reaches an H cell; it never halts if it reaches
an N cell or has infinitely many F iterations. This conclusion
uses the upstream source equivalence and the positive lengths of
the accelerated bursts.

## 3. Injectivity, strict growth, and logarithmic inverse

**Theorem.** F is strictly increasing on its domain, F(d)>d,
and its image below X has O(log X) elements. Given a positive
integer D, one can determine whether it has a reset predecessor
and recover that unique predecessor using O(log D) arithmetic
iterations, without evaluating a forward era of length D.

*Proof.* z_(n+1)−z_n=floor(z_n/2)≥3.
All restart outputs for interval n are of the form
3z_(n+1)−c, c∈{15,17,20}. Across consecutive intervals
the smallest next output is at least 9−5=4 larger than the
largest current output. Within the only interval with two
restart cells (residue 2), the two values increase by 5.
Hence F is strictly increasing and injective.

Moreover d≤S_n+3≤3n+3, whereas
3z_(n+1)−20≥7+9n>3n+3, proving strict growth. From
z_(n+1)−1 ≥ (3/2)(z_n−1), induction gives
z_(n+1) ≥ 1+5(3/2)^(n+1). Thus an output at most X
requires n+1 ≤ log_(3/2)((X+17)/15). There are at most
two outputs per interval.

For the inverse, generate candidate z'=(D+c)/3 whenever
c∈{15,17,20} makes the numerator divisible by 3. There is
one candidate for D≡0 (c=15), at most two for D≡1
(c=17,20), and none for D≡2. In the two-candidate case the
values are consecutive integers, so cannot both lie on the
z-orbit (successive orbit terms differ by at least 3).

The floor map f(z)=floor(3z/2) is strictly increasing.
An integer y has a natural predecessor iff y mod3≠2,
and then the unique predecessor is ceil(2y/3).
Iterate this inverse until hitting 6, a value below 6,
or a failed residue. Restrict candidates to y>6.
Successful traversal supplies the unique index n+1,
predecessor z_n, and S_n by adding 3−e_j for j<n.
Check the constant c against the four terminal rows,
and reconstruct d=S_n+B for the corresponding restart B.
The number of inverse iterations is logarithmic because
each y≥9 shrinks by a factor at most 7/9.
This proves the theorem.

The inverse iterates can themselves be applied until there is
no reset predecessor. For any proposed terminal fuel, this
computes the unique ancestral root and therefore decides whether
that proposed terminal is reachable from the authentic root 1.
It does not enumerate or prove the absence of every possible
terminal fuel. For example, the prepared input d=3 restarts
at 12 and then halts, so a universal claim that every reset
output is safe would be false.

## 4. A non-Presburger obstruction

**Theorem.** The set H of prepared root fuels d that halt in
their *first* era is not ultimately periodic. In particular it
is not definable by a unary Presburger predicate, or recognizable
by a finite automaton reading the unary representation of d.

*Proof.* H is exactly the set of S_n for which z_n is even.
Both odd and even parity occur infinitely often: otherwise
the sequence of parities is eventually constant, which is
ruled out by the following more general argument.

Suppose the e_n have an eventually periodic suffix of period p>0.
For z values Z_j=z_(m+jp) on that suffix, unrolling
2z_(i+1)=3z_i−e_i gives

    2^p Z_(j+1)=3^p Z_j−C

with C independent of j. Subtract consecutive equalities and
write Δ_j=Z_(j+1)−Z_j>0. Then
2^(pj) Δ_j = 3^(pj) Δ_0. Coprimality forces
2^(pj) | Δ_0 for every j, contradicting Δ_0>0.
Therefore the parity word is not eventually periodic.

Between consecutive even positions n<n' there are exactly
n'−n−1 odd positions. The gap in their H values is
S_(n')−S_n=3+2(n'−n−1). Thus the successive gaps in H
uniquely determine the entire parity word from its first even
position. If H were ultimately periodic, its eventually
repeating residue pattern would have a periodic sequence of
successive gaps, and hence the reconstructed parity word would
be eventually periodic. Contradiction.

As a second proof of a related stronger-alphabet obstruction,
the full terminal-type word H/N/R is not eventually periodic:
its prefix-free codewords can be decoded by a finite parser,
and on an eventually periodic input the parser's phase at code
boundaries must eventually repeat, giving an eventually periodic
mod4 itinerary. The same contradiction applies.

This rules out an exact fixed-modulus or Presburger classification
of *all prepared first-era halt inputs*. It does not rule out a
stronger invariant of the special blank-root reset chain.

## 5. Authentic root prefix and the remaining mathematical question

The exact first four reset values, starting with d=1, are:

| d | Boundary n | z_n mod4 | B=d−S_n | Next d |
|---:|---:|---:|---:|---|
| 1 | 0 | 2 | 1 | 7 |
| 7 | 2 | 1 | 2 | 42 |
| 42 | 16 | 1 | 2 | 16170 |
| 16170 | 6455 | 2 | 3 | 3z_6456−15 |

The last expression is an exact integer of 1,139 decimal digits
(about 1.149970678×10^1138). The provided independent arithmetic
script reproduces the index, residue, cumulative fuel S_6455=16167,
and the full integer, and cross-checks the inverse against the
forward map. The fourth value is not an estimate of the eventual
halting time. Its next era involves a boundary index of order
10^1138; merely replaying the countdown is not a viable strategy.

The remaining problem is precise: decide the fate of the sparse
increasing chain of initial fuels generated by F from 1, with
H/N determined by the universal floor-3/2 itinerary. The exact
inverse and nonperiodicity obstruction clarify which arithmetic
approaches can be useful. No finite simulation, heuristic sink
probability, or periodic residue approximation supplies a
blank-root verdict. The exact BB(6) maximum remains open.

## Lean status (2026-11-30 01:10 UTC)

The arithmetic `FloorClock.lean` source closure passed on Lean 4.36.0-rc2 in [run 46330980738](https://github.com/FlareZ123/bb6/actions/runs/46330980738), head `388488e47db84529c1d9cd0acad081071a2e3ed3`. This verifies the floor-clock quotient and first-return reachability theorem against the transcribed arithmetic rules. It is not a new original-source nonhalting theorem. The additional `ClockIntervals.lean` interval/inverse formalization has separate queued run 46331476265; no acceptance claimed for that file yet.
