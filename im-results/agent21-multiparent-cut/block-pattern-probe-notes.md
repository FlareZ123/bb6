# Raw17 F1 block-pattern probe

**Status:** exploratory simulation evidence only; no Lean theorem or halting conclusion follows from these observations.

## Method

`block_pattern_probe.py` adapts the tape-compression procedure in Appendix D of [Dos Santos et al., *At the Limits of Computability*](../../resources/2026-11-07-deepmind-autonomous-bb6-discovery.md). It greedily selects repeated blocks with score `repetitions / block_length`, applies the one-step boundary lookahead, and groups configurations by left/right block-symbol patterns, state, and head direction while recording block exponents.

The current Raw17 parent table is:

```text
1RB---1RC0LC1LB0RD0RD0LE0RF---1LE---
```

## Initial prototype observations

A JavaScript prototype of the same compression rule was sampled for 1,200 steps on selected F1 assignments:

- **F1=0LC:** after step 14, the dominant pattern is left blocks `[1,0]`, state `D`, direction `R`, empty right side. It occurs 1,186 times in the sample; the exponent vector is `(1,n)` with `n` increasing by one per step. This is the simple D0 rightward sweep and is a strong candidate for a small BlockFAR certificate.
- **F1=0LB:** several compressed patterns recur every 14 steps. For example, the `C,L` pattern with right block `[10]` has a single exponent increasing by one at each return. This suggests a one-counter macro-cycle rather than an exact translated configuration cycle.
- **F1=1LC:** multiple compressed patterns recur with changing two-sided exponent vectors, including patterns whose observed vectors alternate among forms such as `(1,n)`, `(2,n-1)`, and `(1,n+1)`. This looks like a piecewise-affine macro system and is a better target for the paper's conjecture-and-prove workflow than raw simulation alone.

These are finite-sample observations from the prototype, not validated outputs of the committed Python script yet. In particular, do not infer an all-time invariant or classify any branch as nonhalting from recurrence in the sample.

## Next steps

1. Run `python3 block_pattern_probe.py --moves 0LC 0LB 1LC --steps 5000` and confirm the prototype observations.
2. For F1=0LC, try the existing BlockFAR generation path first.
3. For F1=0LB and F1=1LC, derive explicit exponent-vector transition rules from consecutive occurrences, include boundary/exception cases, and prove the complete macro transitions in Lean against the original Raw17 semantics.
4. Use the successful source-accepted cut run `46239736362` and its artifact `15301557833` as the current cut-tree baseline; inspect actual residuals before adding more certified targets.

## Expanded 11-branch prototype sample (1,200 steps)

A second JavaScript prototype run using the same `K=16` compression and lookahead sampled all 11 candidate cap branches. The following dominant patterns and return intervals were observed; these are empirical only and must be reproduced by `block_pattern_probe.py` before relying on them.

| F1 assignment | Dominant compressed phase | Observed return interval | Exponent change |
|---|---|---:|---|
| `0LB` | state C, direction L, right block `10` | 14 steps | right exponent `k → k+1` |
| `0LC` | state D, direction R, left blocks `1,0` | 1 step | zero-run exponent `n → n+1` |
| `0RB` | state D, direction R, left block `10`, right blocks `1,0` | 12 steps | left exponent `k → k+1` |
| `0RC` | state D, direction R, left blocks `1,0` | 1 step | zero-run exponent `n → n+1` |
| `1LB` | state D, direction R, left blocks `1,0` | 1 step | zero-run exponent `n → n+1` |
| `1LC` | state D, direction R, left blocks `1,0`, right block `1` | three phases of 11, 8, 17 steps | phase exponents cycle `(1,1;1) → (1,2;2) → (2,1;2) → (1,1;3)`; net right exponent `+2` per 36 steps |
| `1LF` | state E, direction L, right block `1` | 3 steps | right exponent `k → k+1` |
| `1RA` | state D, direction R, left block `100`, right block `1` | 11 steps | left exponent `k → k+1` |
| `1RC` | state C, direction R, left block `1`, right blocks `1,0,1` | 11 steps | left exponent `k → k+1` |
| `1RD` | state D, direction R, left blocks `1,0` | 1 step | zero-run exponent `n → n+1` |
| `1RE` | state F, direction R, left block `10` | 4 steps | left exponent `k → k+1` |

The `1LC` phase transitions are particularly suggestive of a three-phase affine return map. A rigorous proof must establish the exact represented tape configurations, the finite-step transition equations for every exponent in the invariant domain, and the base/exception cases. Do not promote these sampled rules to a theorem.
## Exact symbolic candidate for F1=1LC

Snapshots from the 1,200-step prototype give the following concrete tape forms (finite nonblank region shown; blanks extend infinitely outside):

- `A(k)`: `1 0 [D>] 1^k`, first observed at step 14 with `k=1`.
- `B(k)`: `1 0 0 [D>] 1^k`, first observed at step 25 with `k=2`.
- `C(k)`: `1 1 0 [D>] 1^k`, first observed at step 33 with `k=2`.

Here `[D>]` means state D with the head at the first cell of the right-hand block, reading a `1` and with the directed-head convention pointing right. The concrete sampled tape snapshots were:

| Step | Head | One positions relative to the fixed origin | Pattern |
|---:|---:|---|---|
| 14 | 2 | `{0,2}` | `A(1)` |
| 25 | 1 | `{-2,1,2}` | `B(2)` |
| 33 | 1 | `{-2,-1,1,2}` | `C(2)` |
| 50 | 0 | `{-2,0,1,2}` | `A(3)` |

**Conjectured exact macro rules on the observed reachable domains:**

```text
A(k) --11 steps--> B(k+1)   (odd k ≥ 1)
B(k) -- 8 steps--> C(k)     (even k ≥ 2)
C(k) --17 steps--> A(k+1)  (even k ≥ 2)
```

Thus `A(k)` returns to `A(k+2)` after 36 steps, preserving odd `k`. The observed orbit is `A(1) → B(2) → C(2) → A(3) → B(4) → C(4) → A(5) → …`. If these transition lemmas hold on the stated domains, and the represented configurations never read the unassigned A1/E1 slots, then every completion of the F1=1LC partial table follows an infinite trajectory. This is a concrete target for a Lean fixed-arity pattern proof. The sampled base cases do not establish the quantified rules.
### Base-case transition traces

The finite traces from the sampled base configurations are:

- `A(1) → B(2)` (11 transitions): `D1, E0, F0, E0, F1, C0, B1, C0, B0, C1, D0`.
- `B(2) → C(2)` (8 transitions): `D1, E0, F0, E0, F1, C0, B0, C1`.
- `C(2) → A(3)` (17 transitions): `D1, E0, F0, E0, F1, C0, B1, C1, D0, D1, E0, F0, E0, F1, C0, B0, C1`.

These sequences are a useful finite proof skeleton: the same short transition words recur, while the tape-pattern exponents change. A formal proof must still show that the pattern family is preserved and that each trace is valid for every exponent in its stated parity domain.
**Naming and hole-avoidance clarification:** `A(k)`, `B(k)`, and `C(k)` are macro-phase names, not Turing-machine states; the displayed head state in all three families is machine state D. The sampled transition words visit only machine states B,C,D,E,F, and every E visit is on symbol 0, so neither unassigned slot A1 nor unassigned slot E1 is read in the observed macro traces. A formal closed-pattern proof must establish this avoidance invariant for all exponents.