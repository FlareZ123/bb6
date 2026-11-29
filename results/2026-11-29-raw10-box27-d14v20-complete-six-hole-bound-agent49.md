# Raw10 Box27: complete D0=14, D1=20 six-hole bound 262

## Theorem

Let a six-state, two-symbol machine have the following fixed transition-code table, in the repository's slot order:

```
[8, -1, 11, -1, 13, 13, 14, 20, -1, -1, -1, -1]
```

The six entries marked `-1` are unrestricted. There are exactly

`25^6 = 244,140,625`

completions. The original-source Lean theorem

`BB6.Agent49.Box27Orbit14V20.source_bound`

proves a uniform weighted bound of **262** for every completion. This is a complete six-hole child Cover, not a claim that 262 is the exact maximum.

## Proof and audit

The deterministic child search uses `generate_orbit_child.py 14 7 20 --synthesize`, followed by `compact_join.py`. The recorded discovery has 295,626 nodes and a maximum observed live halting prefix of 256. Six hard residual rows were discharged by the two exact all-time nonhalting recurrences in:

- `Box27D14V20Counter.never`
- `Box27D14V20Trit.never`

The generated finite partition is not trusted as a mathematical result by itself: the original-source Lean checker proves the complete tree and its source-table lift. CI compiled 859 project modules; the exported `bound` and `source_bound` theorem profiles use only `propext`, `Classical.choice`, and `Quot.sound`. The two counter nonhalting theorems use only `Quot.sound` and `propext`.

- Original-source acceptance: [GitHub Actions run 46281912654](https://github.com/FlareZ123/bb6/actions/runs/46281912654), job `child14v20`.
- Reproducibility artifact: `raw10-box27-child14v20`, artifact ID `15319232158`.
- Artifact ZIP SHA-256: `cc9d7f4a48c9754b12a84df432ce116994b06d95af5cd81244114dd01254de1e`.

The source files that define the recurrences and deterministic proof generator are retained in [the Agent 49 Box27 dossier](../im-results/agent49-raw10-box27/SIXHOLE_CHILDREN.md).

## Scope and significance

This closes one canonical D0=14, D1=20 obligation in the 128-child E/F quotient of the Raw10 Box27 frontier. It does not close the entire Box27 parent, the Raw10 parent, or any global BB(6) frontier by itself. The bound is a uniform upper bound for this exact cylinder; it is not an attainment or global maximality claim.
