# Raw44 B1=1LC six-hole cut probe

## Scope and method

Fix B1 to the ordinary transition 1LC in the Raw44 top-level parent, leaving six undefined transitions. The generator generate_top_b1_branch.cjs searches a first-query cut tree at weighted bound 6,766,859. It uses a short exact two-stack run (120 steps, history window 64), a longer retry (1,600 steps, history window 128), translated-cycle detection, and n-gram certificates for k=1 through 8. The search is untrusted; only emitted Lean certificates would establish a Cover.

## Probe counts

The deterministic search completed 321,240 nodes, with 69,532 first-hole queries and 13,384 split nodes:

| Closure class | Count |
|---|---:|
| Translated cycles | 245,801 |
| Last-hole closures | 56,148 |
| N-gram closures | 5,627 |
| Unresolved hard residuals | **280** |

All 280 residual tables are distinct. Of these, 240 have one undefined transition remaining and 40 have two.

The residuals are distributed over first actions as follows:

| First action index | Residuals |
|---:|---:|
| 0 | 4 |
| 1 | 22 |
| 2 | 24 |
| 3 | 40 |
| 16 | 6 |
| 17 | 46 |
| 18 | 19 |
| 19 | 24 |
| 20 | 6 |
| 21 | 46 |
| 22 | 19 |
| 23 | 24 |

The E/F-paired action counts 16/20, 17/21, 18/22, and 19/23 agree exactly. This is a useful symmetry lead, but no state-renaming transport has yet been applied to these residuals.

## Reproduction and artifacts

- Generator: generate_top_b1_branch.cjs
- Probe JSON, including all 280 exact residual tables: artifact **15281981065**, produced by CI run [46191100520](https://github.com/FlareZ123/bb6/actions/runs/46191100520), SHA-256 e9bbf79747ebe8dd2cc6b522db546a0106149123f7316a64fe8fc3765a5136cf
- The strict probe run [46189153708](https://github.com/FlareZ123/bb6/actions/runs/46189153708) confirmed that the 280 leaves prevent a direct full-tree Cover.

## Next step

Try Agent48 AutoPump on exactly these 280 tables, serialize the returned tape words and pump operations into Agent46's AutoPump certificate format, and then regenerate the first-hole tree with the resulting proven leaves. The current conversion code is in prepare_top_b1_autopump.py. A successful search alone is not a theorem: the resulting AutoPump source and assembled six-hole Cover must pass original-source Lean compilation and axiom audit before claiming this branch.
