# Cryptid D: 3-adic orbit formulation of the I9 root

**Status:** intermediate research direction, not a proof of halting or nonhalting.

## Exact return arithmetic

For a prepared section `(n,w)`, let
`r = n mod 3`, with `D_0=3`, `D_1=4`, `D_2=2`.
The return evaluator computes `step(w,r)=(c,w')` and updates

```
n' = 8 * ((n - D_r) / 3) + c.
```

Set
`delta = 3*c - 8*D_r`.
Then the exact affine identity is

```
3*n' = 8*n + delta.
```

For an infinite return trajectory `(n_t,w_t)`, with offsets `delta_t`, induction gives

```
3^t * n_t
  = 8^t * n_0
    + sum_{j=0}^{t-1} 3^j * 8^(t-1-j) * delta_j.
```

This also has an exact 3-adic limit. Since every `n_t` is an integer, it lies in `Z_3`; hence
`(3/8)^t * n_t -> 0` in `Q_3`. Dividing the identity by `8^t) and taking the 3-adic limit yields

```
n_0 = - sum_{j=0}^infinity 3^j * 8^(-j-1) * delta_j
     in Z_3.
```

Thus the infinite suffix-dependent offset stream is a signed, state-dependent 3-adic expansion of the initial unary parameter. For the blank-root section I9, `n_0=9` and `w_0=""`.

This is an exact reformulation of the return recurrence, not a claim that the offsets form a canonical rational-base expansion.

## Full-branch 3-adic coding

There is an exact reason the residue itinerary is naturally compared with Haar measure. Fix any suffix w and residue r, and write n=r+3k. Since D_r is congruent to r modulo 3, the return formula becomes

```
n' = 8*k + c(w,r) - 8*(D_r-r)/3.
```

The final two terms are an integer constant depending only on w and r. Multiplication by 8 is a unit in Z_3, so this branch maps the cylinder n congruent to r modulo 3 bijectively onto Z_3. The three residue cylinders partition Z_3. Iterating this argument shows that every finite residue word of length t specifies one cylinder modulo 3^t, and the map from that cylinder to the final parameter n_t is bijective.

Consequently, for fixed initial suffix, the infinite itinerary map from n_0 in Z_3 to the ternary residue sequence is a Haar-measure-preserving coding by the full one-sided ternary shift. The suffix sequence is a deterministic function of the residue prefix. The first-return codeword probability under Haar measure is therefore exactly 3^(-length), which explains the probabilities used in the comparison table below.

This does **not** show that the particular integer n_0=9 has a normal or dense itinerary. That point-specific normality/density question is the hard remaining step; almost-everywhere statements do not settle it.

## Raw itinerary block-frequency diagnostic

The updated `first_return_stats.js` also counts every overlapping ternary block of lengths 1 through 8 in the first 100,000 I9 branch residues. Every one of the (3^k) blocks occurs at least once. The chi-square statistic against the uniform block-count expectation is close to the degrees of freedom (3^k-1) at these lengths:

| Block length k | Windows | Bins | Minimum count | Maximum count | Empty bins | Chi-square |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 100,000 | 3 | 33,227 | 33,395 | 0 | 0.513 |
| 2 | 99,999 | 9 | 11,044 | 11,198 | 0 | 1.890 |
| 3 | 99,998 | 27 | 3,660 | 3,757 | 0 | 4.920 |
| 4 | 99,997 | 81 | 1,151 | 1,313 | 0 | 55.628 |
| 5 | 99,996 | 243 | 343 | 469 | 0 | 221.704 |
| 6 | 99,995 | 729 | 106 | 183 | 0 | 726.511 |
| 7 | 99,994 | 2,187 | 27 | 78 | 0 | 2,137.198 |
| 8 | 99,993 | 6,561 | 3 | 34 | 0 | 6,505.849 |

This is a descriptive finite-prefix normality diagnostic, not a statistical proof of normality and not an all-time density theorem. The full-branch coding explains why Haar-random parameters have uniform ternary block frequencies; the unresolved issue is whether the particular point 9 has that property.

## Independent exhaustive 108-depth halting-cylinder count

Run:

```sh
node im-results/agent32-cryptid-D-3adic-orbit/halting_cylinder_dp.js
```

This second dynamic program does **not** stop at empty-suffix returns. It explores every ternary residue prefix from the empty suffix, aggregates exact path multiplicities by the current binary suffix, and stops only on terminal branches. It checks exact prefix-mass conservation at every depth.

The independent enumeration found:

- no terminal branch at any depth below 108;
- exactly 1,057,916,215,296 terminal residue cylinders at depth 108;
- 3,381,391,913,522,726,342,930,221,472,392,241,170,197,469,535,633,265 surviving prefixes at depth 108;
- 245,366 distinct suffixes encountered;
- 952,946 cached first-exit configurations and 940,184 cached section steps;
- terminal-cylinder density 3.1286412292678173e-40.

The exact count agrees with the existing D-root halting-cylinder result in `im-results/agent26-d-halting-density/`. This is an independent exhaustive finite-depth computation with exact BigInt accounting; it validates the 108-depth cylinder count, **not** the claim that the particular I9 parameter 9 lies in one of those cylinders.

## Normality caveat

The point-specific density question resembles normality problems in rational-base numeration. Andrieu, Eliahou, and Vivion's 2025 paper *A Normality Conjecture on Rational Base Number Systems* conjectures normality for certain minimal/maximal words and supports it with extensive numerical evidence. See `resources/2025-rational-base-normality.md`.

This is only an analogy. The D-root's offsets depend on the suffix and can be signed; its induced map is not identified with the canonical fixed-base p/q digit algorithm. The useful warning is that matching Haar frequencies in a finite sample is not a proof that the specific point 9 is generic.

## Reproducible finite-prefix observation

Run:

```sh
node im-results/agent32-cryptid-D-3adic-orbit/probe.js
```

The script independently implements the same one-sided return evaluator used in the existing root replay work, checks `3*n' = 8*n + delta` at every step, and records residue coverage for the first 100,000 returns of I9.

The in-session reproduction found:

- no terminal event in the 100,000-return prefix;
- all (3^8=6,561) residues of `n_t mod 3^8` occur in the full prefix;
- the empty-suffix subsequence occurs about 61,000 times and covers 6,560 of the 6,561 residues modulo (3^8);
- the trajectory visits 93 distinct suffixes in this prefix.

The script prints the exact missing residue (if any), exact counts, final integer bit length, and final suffix. These are finite computational observations only. They do not establish density, recurrence, or a future terminal event.

## Why this changes the research target

The existing D-root work establishes a large family of halting cylinders: for each fixed suffix, the density work exhibits more than (10^{12}) halting residue classes modulo (3^{108}). It also proves a (3^{481})-state lower bound for the relevant finite regular-language safe-invariant approach. See:

- `im-results/agent26-d-halting-density/README.md`
- `im-results/agent26-d-halting-density/DRouteDensity.lean`
- `im-results/agent32-d-route-dag/README.md`
- `im-results/agent50-d-root-100k/README.md`

For the I9 root, empty suffixes recur frequently in the observed prefix. If the subsequence of unary parameters at empty-suffix visits were proved dense in `Z_3`, it would necessarily enter one of the nonempty halting cylinders for the empty suffix, proving that the blank-root trajectory halts. More generally, a proof that the joint orbit `(n_t,w_t)` is dense in a component intersecting a terminal cylinder would suffice.

The finite-prefix coverage is suggestive but cannot be promoted to an all-time density claim. Conversely, proving nonhalting requires an explicit non-regular 3-adic invariant separating the actual orbit from **all** terminal cylinders, not merely the currently enumerated 108-return family.

## Next decisive work

1. Derive the exact first-return map to the empty suffix, including its full arithmetic branch partition, rather than extrapolating the 100,000-step sample.
2. Determine whether that induced map is topologically transitive/minimal on the relevant 3-adic component, or construct a counter-invariant.
3. If density is the route, prove that the specific point (9) (not merely Haar-almost every point) has an orbit meeting a terminal cylinder.
4. If nonhalting is the route, give a forward-invariant description that excludes every possible terminal path, including paths longer than 108 returns.

No claim in this note belongs in `results/` yet.


## Induced first-return map to the empty suffix

A second exact enumeration treats the suffix evaluator as a ternary prefix tree. Starting from the empty suffix, each residue digit r in {0,1,2} determines the next suffix. Stop a branch at its first return to the empty suffix or at a terminal event. The first-return residue words form a prefix code.

The new script

```sh
node im-results/agent32-cryptid-D-3adic-orbit/first_return_stats.js
```

does two calculations:

1. Dynamic programming over all residue prefixes, aggregating paths that reach the same suffix. It enumerates the first-return code through depth 80.
2. The actual I9 trajectory for 100,000 returns, recording the consecutive residue word between successive empty-suffix visits.

Exact depth-80 suffix-tree observations:

- 59,570 nonempty suffix states in the frontier;
- 38,371,285,641,420,304,251,859 active residue prefixes;
- active-prefix count is below 2^80;
- the fraction of all 3^80 prefixes that have not returned to empty suffix by depth 80 is approximately 2.5960e-16;
- no terminal branch occurs before a first return to empty suffix in this tree.

The last item is only about paths stopped at their first empty-suffix return; it does not rule out a terminal event after one or more such returns. The mass accounting is exact: at each depth d, all 3^d residue words partition into first-return cylinders, first-terminal cylinders, and prefixes still in the frontier.

For the I9 trajectory, 100,000 original returns contain 61,002 completed empty-suffix first-return blocks. Their length frequencies closely match the Haar probabilities predicted by the exact code counts. For example:

| Block length | Number of first-return codewords | Haar probability | I9 empirical frequency |
|---:|---:|---:|---:|
| 1 | 2 | 0.666667 | 0.666470 |
| 2 | 2 | 0.222222 | 0.222681 |
| 3 | 1 | 0.037037 | 0.037441 |
| 4 | 2 | 0.024691 | 0.024245 |
| 5 | 5 | 0.020576 | 0.020540 |
| 6 | 9 | 0.012346 | 0.012278 |
| 7 | 17 | 0.007773 | 0.007393 |
| 8 | 18 | 0.002743 | 0.003000 |

This is strong finite-sample evidence that the I9 induced orbit behaves like Haar measure for short first-return blocks. It is **not** a proof of ergodicity, normality, or density for the particular point 9.

For a first-return word W of length m, with offsets delta_j along that path, define

```
C_W = sum_{j=0}^{m-1} 3^j * 8^(m-1-j) * delta_j
F_W(n) = (8^m * n + C_W) / 3^m
```

The domain of F_W is the residue cylinder modulo 3^m specified by W. Since 8^m is a 3-adic unit, each such branch maps its domain bijectively onto Z_3. Thus the empty-suffix first-return system is a countable full-branch 3-adic map wherever its first-return code is complete.

This sharpens the research target: establish completeness/ergodicity of the induced map and, crucially, prove that the specific initial point 9 has a dense orbit under it. If so, it must hit a positive-measure terminal cylinder for the empty suffix. The empirical codeword-frequency match is motivation for that theorem, not a substitute for it.
