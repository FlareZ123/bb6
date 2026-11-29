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
