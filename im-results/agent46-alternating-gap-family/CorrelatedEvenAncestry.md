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

The only recurrent normalized shape encountered in the shallow clean
partitions is 21 3^(2+x) 20. For x>=2 the exact five-step normalized cycle
decrements x by two and emits six leading 3s. The residual x=0,1 has its
first even word 20 3^11 2 or 20 3^14 2 respectively, neither containing a
4. Restoring any stripped leading 3s cannot introduce a 4. The code checks
the five symbolic branches and both finite residues. Therefore these
cycles have empty intersection with all three target diagonals.

The initial source domain is all clean E(m,...) words with at most two
4 delimiters, with each counter partitioned as 0,1,2+x. No claim is made
about arbitrary dirty sources or longer sources, or the blank orbit.
Reproduce with node correlated-even-ancestry.js 2.

## Exact shallow sweep

```json
[
  {
    "f": "0RB",
    "depth": 2,
    "shapes": 39,
    "nodes": 13576,
    "even": 1404,
    "matching": 27,
    "halt": 22,
    "ray": 28,
    "cycle": 1,
    "closedCycle": 1,
    "cap": 0,
    "hits": 0,
    "unknown": 0
  },
  {
    "f": "1LA",
    "depth": 2,
    "shapes": 39,
    "nodes": 13742,
    "even": 1468,
    "matching": 27,
    "halt": 22,
    "ray": 54,
    "cycle": 2,
    "closedCycle": 2,
    "cap": 0,
    "hits": 0,
    "unknown": 0
  }
]
```
