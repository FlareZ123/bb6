# Four-root screen against the 108-step A-halting path

**Status: finite model evidence only.** This is not a Lean theorem about the composed blank-root trajectories, does not prove any root halts or runs forever, and is not an exact BB(6) result.

The screen reuses the conditional F-section transducer in
`im-results/agent36-cryptid-trace/trace_four_starts.py` for 30,000 macro
returns from each authentic root:

| Root | Seed | Initial primitive offset |
|---|---:|---:|
| D0-A | 9 | 36 |
| D3-B / I5 | 5 | 15 |
| D2-C | 15 | 92 |
| D1-F | 39 | 403 |

It checks all twelve checkpoints of the known 108-step halting path, at
macro indices 0, 10, 20, ..., 100, 107. For checkpoint (j), the exact
family is

[
  (n,s) = (D_j + 3^{108-j}8^j k, s_j),qquad kinmathbb N.
]

The test therefore requires exact suffix equality, (nge D_j), and
divisibility by the **full** modulus (3^{108-j}8^j). A match modulo only
(3^{108-j}) is necessary but not sufficient. Checkpoint constants and
suffixes are copied into the reproduction script from
`im-results/agent2-root-language-exit/halting-cylinder-DRegular-probe.md`.

## Results after 30,000 model macros

<text> </text>

| Root | Distinct suffixes | Max suffix length | Empty-suffix states | j=0 max (v_3(n-D_0)) | j=10 matches / max (v_3) | Exact checkpoint hits |
|---|---:|---:|---:|---:|---:|---:|
| D0-A | 74 | 25 | 18,258 | 8 (macro 13,233) | 2 / 0 (max at 20,667) | 0 |
| D3-B / I5 | 75 | 25 | 18,147 | 8 (macro 7,236) | 5 / 2 (max at 6,389) | 0 |
| D2-C | 75 | 25 | 18,219 | 9 (macro 2,351) | 6 / 2 (max at 12,689) | 0 |
| D1-F | 74 | 25 | 18,274 | 8 (macro 15,355) | 1 / 0 (at 21,860) | 0 |

No state in any of the four 30,000-step traces matched any of the twelve
checkpoint families. Only the empty suffix ((j=0)) and the (j=10)
suffix `010101011` occurred among the checkpoint suffixes; the (j=20)
through (j=107) suffixes did not occur.

The (j=0) congruence requires (v_3(n-D_0)ge108); the best observed
values were only 8, 8, 9, and 8. The (j=10) congruence requires at least
98 powers of 3; the best observed value was 2. Thus the exact 8-adic
factor cannot rescue any candidate: the necessary 3-adic condition already
fails by a very large margin.

The D3-B/I5 root is particularly informative: among its 18,147 empty-suffix
states, the values of (nmod 3^7) cover all 2,187 residues, and the best
match to (D_0) is (v_3(n-D_0)=8) at macro 7,236. D2-C reaches valuation
9. All four roots cover all residues modulo (3^6); D0-A covers 2,186 of
2,187 residues modulo (3^7). These are empirical occupancy statistics,
not a transitivity or ergodicity proof.

The final model states after 30,000 macros have unary parameters of 12,780
or 12,781 decimal digits and accumulated times of 84,906–84,911 bits.
These are not BB(6) lower bounds unless the corresponding machine is later
proved to halt.

## Reproduction

From the repository root:

```bash
python3 im-results/agent35-four-root-cylinder-screen/screen_four_roots_against_A108.py
```

The script imports Agent36's shared transducer rather than reimplementing
its branch rules. It emits per-root rule counts, suffix statistics, the
full checkpoint screen, final state sizes, and a SHA-256 trace digest.
Use `--steps N` to change the finite horizon.

The numerical summary above was computed with an independent BigInt port
of the shared transition rules. The port was cross-checked on the C-to-D1
ten-step checkpoint and on the D3-B/I5 seed-5 path through its 1,711-step
DRegular exit. The Python reproduction script is committed for a direct
same-runtime rerun.

## Research implication

The next valuable problem is not to extend another arbitrary finite scan.
It is to characterize the induced return map on empty-suffix states and
prove (or refute) a 3-adic transitivity/ergodicity property for the actual
four seeds. The observed low-precision residue coverage is consistent with
broad 3-adic exploration, but says nothing rigorous about the required
108-digit cylinder. A proof for the four fixed seeds—not a generic
measure-one argument—is needed to turn this direction into a BB(6) result.
