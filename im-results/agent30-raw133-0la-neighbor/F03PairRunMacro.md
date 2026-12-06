# F03 paired run-token dynamics (exact paper-level reduction)

**Status:** exact positive-cost macro semantics for the two outstanding F03 literals differing at B1. The authentic orbit decision remains open; this is neither a source-accepted Cover nor a Canonical37 decrement. The reduction turns the remaining safety problem into a local rewrite system on run-length tokens, rather than a primitive TM search. It also removes the need to establish the B1 guard independently.

Tables (the only unassigned row is E1):
```
p0 = 1RB0LF1RC0RB0RD0RB1LE0RB0LA---0LC0LD
p1 = 1RB0LF1RC1LC0RD0RB1LE0RB0LA---0LC0LD
```

## Boundary representation

At state A let L be the scanned cell and cells to its left, nearest first, with infinitely many trailing zeroes. R is the cells strictly to the right, nearest first. Write R as
`0 1^m (0^g 1^n)*`, where every run length is positive, every separator g is 2 or 3, and the final run is followed by blank zeroes. Use a list of right run lengths with gaps 2/3. At A0 the first run length is exactly 1; at A1 it can be arbitrary. The initial blank section is a separate 5-step bridge, with L=11 followed by blank zeroes, R=01. The other boundary rules below preserve this shape. At every complete macro boundary only the left head and the right run list determine the next rule.

## Exact A1 rules

For an arbitrary untouched left suffix X, right suffix Y, and R=0Y (Y begins 1), primitive local identities for p0 are
```
L=100 X, R=0Y  -> L=X,   R=0100Y   (5)
L=101 X, R=0Y  -> L=10X, R=011Y    (7)
L=111 X, R=0Y  -> L=10X, R=011Y    (7)
L=1100X, R=0Y  -> L=X,   R=01000Y  (4)
L=1101X, R=0Y  -> E1 query after 3 defined steps.
```
Here leading zeroes in R are literal, not padding. For example, 100 first writes zero at A1, moves to F0, then C0, D0, E0, and returns to A on X; its written prefix to the right is 010 before the former R. For 101 and 111 the respective paths are A1,F0,C1,B0,C0,D0,E0 and A1,F1,D1,B0,C0,D0,E0. For 1100 the path is A1,F1,D0,E0. No B1 is queried in these rules. The two tables have identical paths and costs here.

Compress these identities by induction. Let the nearest left one-run have length u, and its following zero-run have length v (possibly infinite). Let the first right run have length m. Every safe grouped rule ends by pushing a new singleton right run.
- u=1, v>=2: delete the first one and two zeroes, push 1 with gap 2 before the existing right list; cost 5.
- u=2, v>=2: delete the first two ones and two zeroes, push 1 with gap 3; cost 4.
- u=2, v=1: unsafe (the following bit is one).
- u=1, v=1: let w be the next one-run length and v' the subsequent zero-run length. Repeat 101 exactly w times, then use 100. Delete the initial one, intervening zero, w ones, and one zero from v'. Increase m by w and push a singleton with gap 2; cost 7w+5.
- u>=3: use 111 once, then 101 exactly u-3 times, then 100. Delete the initial u ones and one zero from v. Increase m by u-2 and push a singleton with gap 2; cost 7(u-2)+5.
Infinite zero-runs stay infinite when finitely many zeroes are deleted. The only possible unsafe boundary is thus a nearest one-run of length exactly 2 followed by a finite zero-run of length exactly 1.

## Exact A0 scan

For a noninitial A0 boundary, write L=0X and the right list as [1,n2,...,nk] up to the first gap-3 separator (or all the way to its blank end). All intervening gaps are 2. If there is a gap-3, write the remaining right list as [h,...].

The scan writes ones at the former A0 position and the following B0 position. It erases the first run in C1 and successive B1 queries. At the end of each run, B0 writes one at the first zero of the gap, C0 reads the second zero, and D reads the next bit. For gap 2 it is D1, which erases the first one of the next run and continues in B, erasing the remaining ones. For gap 3 or blank end it is D0, which writes one and moves left to E0 on the just-written zero; E0 moves left to A at the B-written one. Thus the exact output is
```
L' = (1 0^(nk+1)) ... (1 0^(n2+1)) 1011 X
R' = 01                         (blank end)
  or 0 1^(h+1) followed by the remaining old gaps and runs (gap 3).
```
The exact p0 cost is sum(n_i+2) over the consumed runs (n1=1), plus 4. In p1 every erased B1 adds exactly two primitive steps: each such query has an explicit zero immediately left, since it follows C1, D1 or a previous B1, each of which wrote zero and moved right. The existing `F03PairBridge.lean` one-to-three-step identity applies. Its endpoint is identical and the added cost is 2 sum(n_i-1). This supplies the B1 guard on **all** paths in the represented macro domain, not only on a finite sample. The initial 5-step bridge and all grouped A1 rules never query B1.

## Local run-token rewriting (next proof target)

Represent the left stack in far-to-near order by a left blank sentinel Z and alternating finite one/zero runs o(u), z(v), omitting the infinite outer zero-run. The right list has tokens r(n), g2/g3 and a right end E. A denotes a boundary; S denotes a partially accumulated A0 scan. Its elementary rewrites are:
```
Z A r(1)          -> Z o(2) z(1) S
z(v) A r(1)       -> z(v-1) o(2) z(1) S   (v>=2)
o(u) z(1) A r(1)  -> o(u+2) z(1) S
S g2 r(n)         -> o(1) z(n+1) S
S g3 r(n)         -> o(1) A r(n+1)
S E               -> o(1) A r(1) E
```
The grouped A1 rules above are also local token rewrites (at most four left-run tokens and one right-run token). The starting word is `Z o(2) A r(1) E`. The unique bad local pattern is `z(1) o(2) A`. S always has a finite remaining right list and consumes its next gap/run at each internal step, so cannot stall forever. Every grouped A rule and scan segment has positive primitive cost. Exclusion of the bad pattern by any inductive invariant of the token rewrite system suffices for both nonhalting Covers at every bound, including the receiving 1,000,000 bound in F03FiveGraft.

The primitive versus token endpoint/cost correspondence was tested on 2,508 A boundaries through 21,283 primitive steps, with matching tape contents at every checked boundary. This test is supplemental to the identities, not an all-time safety argument. A left-stack-only abstraction allowing arbitrary A0 inserted blocks is unsound as an invariant: its reachable abstract bad prefix is 1101. Primitive bit k-factor widening for k=10 and 12 also reaches a spurious E1. Instead try a correlated regular invariant on the run-token system, with exact small counts and congruence classes for larger counts; only finite inclusion checks of all abstract successors, not the sampled language, would certify it.

## Remaining obligations

1. Prove an inductive exclusion of z(1) o(2) A from the exact start word; or derive a complete authentic orbit decision otherwise.
2. Port the positive-cost identities and chosen invariant to the original source `run0` semantics and its weighted Cover transport. Audit both exact tables against the receiving F03FiveGraft roster.
3. Only upon acceptance, consume the two literals together (5→3 conditional F03 residuals). No claim that this reduction alone proves the pair nonhalting or changes the global 37-parent count.
