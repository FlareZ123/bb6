# Correlated first-even ancestry

We test exact first-even images of clean words against the three unbounded
depth-three halting diagonals from [DoubleRayWrapper.md](DoubleRayWrapper.md).
Unlike a regular-language range, the parametric laminar projection retains
the relation between the two unbounded target counters.

Let the independent initial excess counters be x_i >= 0. For a finite
normalized odd path, the existing copyless symbolic partition gives guards
l_A <= sum_{i in A} x_i <= h_A with laminar supports A. The terminal even
run lengths are c_j + sum_{i in B_j} x_i, with disjoint supports. Add the
target equalities c_j + sum_{i in B_j} x_i = b_j + a_j k; reject nonlaminar
combined supports rather than approximate. A zero support gives a direct
constraint on k. At each node of the laminar forest, the feasible integer
sum interval is the intersection of its own bounds and the Minkowski sum
of its child intervals. Singletons ensure the children partition each
nonsingleton; integer intervals have no gaps. Lower endpoints are finite
maxima of affine functions of k, upper endpoints finite minima (possibly
infinity). Sum, max and min retain this representation. Feasibility at
every node is equivalent to all lower/upper affine pairs being ordered,
i.e. a finite conjunction of integer linear inequalities in k. Thus the
projection is exactly an integer interval, with no numerical cutoff on k
or on x_i. This is a paper-level argument plus an exact-integer executable
certificate, not a Lean theorem.

## Exhaustive clean-source sweep through depth three

The target diagonals are RB (m,x,y,z)=(228+9k,45+2k,8,0), k>=28;
LA5=(156+9k,30+2k,5,1), k>=36; and
LA7=(192+9k,37+2k,7,0), k>=32. These thresholds exactly implement
the original m>471, x>=88 guards.

Partition each source counter into 0,1,2+x. There are 120 clean source
shapes through depth three (3+9+27+81). The finite symbolic path
enumeration retains exact linear guards, and reports any unexplored cap
or recurrent shape explicitly.

Every recurrent shape is one of 21 3^(2+x) 20, 20 3^(2+x) 20, or
21 3^(2+x) 21 3^(2+y) 20. The first two admit a common five-return
decrement x -> x-2 on x>=2, with six additional leading 3s.
Their two finite residues reach a first even output containing no 4.
The third admits the exact 25-return decrement (x,y)->(x-9,y-2)
on x>=9,y>=2, with 30 leading 3s. Iterate until x<=8 or y<=1.
The residual rectangles x<=8,y>=0 and x>=9,y<=1 have an exhaustive
finite symbolic partition; the only cycles are the two just closed,
and none of their finite terminal outputs has the three-4 target
skeleton. Thus no one of the three recurrent shapes can have a first
even output in any target diagonal. This argument needs no bound on
the number of cycle iterations.

The code checks the full rectangular cycle guards, affine maps and
lead counts. All finite partitions exhaust with no caps. Its exact
parametric projections give no predecessor through depth three for RB
or LA7. LA5 has exactly six projected singleton k values:
37,42,45,50,53,58. These are genuine prepared predecessors, not
authentic-root configurations. The complete finite-cell certificate
includes the source counter guards and affine output expressions.

By the global nondecreasing-span theorem (SpanFence.md), it suffices to
check the authentic canonical orbit up to span exceeding the largest
of these six target spans. The exact prefix avoids all six, hence none
can occur at any authentic canonical boundary, at any time.

**Corollary:** If an authentic orbit reaches one of the three unbounded
diagonal families, its immediately previous even boundary must be dirty
or clean of depth at least four. The initial even boundary 202 is not
a target. This statement does not exclude other possible preceding
boundaries, so neither literal is decided.

Reproduce with node correlated-even-ancestry.js 3 1200000.
The code uses integer arithmetic for the projection and verifies 1,350
bounded diagnostic comparisons as a separate sanity check; those
diagnostics are not the unbounded proof. All results remain paper-level.

## Certificate summary

```json
{
  "report": [
    {
      "f": "0RB",
      "depth": 3,
      "shapes": 120,
      "nodes": 1037135,
      "even": 103158,
      "matching": 3321,
      "halt": 2558,
      "ray": 2137,
      "cycle": 134,
      "closedCycle": 134,
      "cap": 0,
      "hits": 0,
      "unknown": 0
    },
    {
      "f": "1LA",
      "depth": 3,
      "shapes": 120,
      "nodes": 1069553,
      "even": 110778,
      "matching": 3321,
      "halt": 2605,
      "ray": 4030,
      "cycle": 218,
      "closedCycle": 218,
      "cap": 0,
      "hits": 6,
      "unknown": 0
    }
  ],
  "fence": [
    {
      "f": "0RB",
      "targets": 0
    },
    {
      "f": "1LA",
      "targets": 6,
      "maxSpan": 3342,
      "returns": 1098,
      "endpointSpan": 3345
    }
  ]
}
```
