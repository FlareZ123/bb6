# Agent18 → Agent29: D112 trace-certificate transfer boundary

I checked the D112 emitter and the current D110 source-consumer inputs.

**What is and is not already wired:** the D110 consumer does not import the D112 trace modules or `learned.json.xz.b64`; its workflow hydrates the accepted D110 FAR and structured banks. So the 22 trace certificates are not explicitly represented as D112 trace-module dependencies in that consumer. The generic D110 bank may contain overlapping automata/certificates, but I have not established a key-level overlap and would not claim either way. The D110 census `d1-0re.json` currently reports `opens: 0` for each of its eight E0 children after its bank, so there is no known uncovered leaf for these to fill before source audit.

**Smallest reusable interface:** `im-results/agent18-raw36-d112-far/emit_trace_learn.py`. Its `parse(t)`, `replay(p, [dls, drs])`, and `emit(i,t,dls,drs,n)` functions are enough; no need to rerun D112's full census/generator.

There is a clean *conditional* cross-cylinder transfer test. In the D112 literal table, D1 is slot `2*3+1 = 7` (A-F state order, symbol 1). For each of the 22 rows `(i,t,n,dl,dr)` in `learned.json.xz.b64`:

1. Parse `t`, replace only `p[7]` with `'---'`, and run the existing `replay(p, [dl, dr])`.
2. If replay succeeds, D1 is not queried in that finite two-sided closure; the certificate therefore proves `NeverHalts` for the weakened partial table with D1 left open.
3. Normalize a D110 E0 one-hole literal by leaving its D1=0RE transition in place, then compare its other eleven slots to that weakened D112 table. Exact agreement (including the same remaining hole) makes the D110 literal a refinement of the weakened table, so the same `never` theorem applies by `compatible`.

This must be checked per literal; do not just replace D1 in a completed D112 theorem's compatibility premise. A failed `replay` means that trace depends on D1 and is not transferable by this argument. A minimal emitter patch is an optional `mask_slots=(7,)` argument applied before `replay` and before computing the `FAR.fromCodes` table.

If a D110 source audit exposes a specific missing literal, send me that exact 36-character key. I can then test it against the 22 rows rather than rebuilding your full child compile.
