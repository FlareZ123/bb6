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
