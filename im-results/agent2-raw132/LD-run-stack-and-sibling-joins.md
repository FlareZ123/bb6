# Raw132 / E0=1LD: exact run-stack obstruction and full candidate child coverage

**Current proof boundary (1 December 2026):** The exact first-hole parent interface and all ten literal E1 child source-closure runs report success. The existing final assembly workflow is now running for the first time, [46599183207](https://github.com/FlareZ123/bb6/actions/runs/46599183207). It must import the actual artifacts and kernel-check `BB6.Agent2Raw132LDComplete.cover` before this entire seven-hole parent can be called covered at weighted bound 100,000. No Raw132 or Canonical37 decrement is claimed.

## New mathematical certificate

Two actual residual transition tables (not the historical misencoded aliases):

- E1=1LE / 10147: `1RB0LA1RC---0RD0RA0RE0LF1LD1LE0RB0LA`
- E1=1LF / 14341: `1RB0LA1RC---0RD0RA0RE1RC1LD1LF1LF0LA`

In FAR codes these are [7,0,11,24,13,1,17,20,14,18,5,0] and [7,0,11,24,13,1,17,11,14,22,22,0]. Earlier aliases used C1=0LA; the first also used E1=1RE. Those earlier statements cannot discharge the literal leaves.

At an A0 hub, encode the tape by two stacks: left entries k denote runs of k ones separated by zeros, right entries (r,s) denote r zeros followed by s ones, beginning at the head. Empty stacks represent infinite blank tails. The local transition rules for both machines have the same stack transformation, although their primitive costs can differ. In the following table k is the nearest left run (0 if none), and the right stack begins with (r,s) if nonempty. All replacements affect only the listed top entries.

| Right input | Left top replacement | Right top replacement |
|---|---|---|
| empty | remove k | (k+3,3) |
| r=2,s=1, following zero run at least 2 or absent | 0,k+2 | remove first |
| r=2,s≥2 | k+2 | (2,s-2), or merge the next zero run with 2 on exact exhaustion |
| r=3,s≥3 | 1,k+2 | (2,s-3), or merge the next zero run with 2 on exact exhaustion |
| r=4 or 5 | remove k | (k+3,s+r-2) |
| r≥6 | remove k | (k+3,3),(r-5,s) |

Other cases are unsafe and must be excluded, not approximated away. In particular a right run of length one may occur internally; it is the hub exposure and successor condition that matter.

The central finite closure is over pairs of exact three-entry prefixes, augmented by a finite set of suffix edges on each stack. For every permitted complete stack, every nonempty suffix must realize an edge from its three-entry prefix to the next suffix prefix. The empty self-edge permits total pops. Pushes generate prefix edges; pops enumerate every edge target. The closure over the blank seed contains 242 prefix pairs, 42 left edges, 121 right edges. No unsafe macro plan is reachable. All 91 possible local head contexts are proved on arbitrary untouched tails by literal Lean reduction. A quotient by binary-list value handles redundant trailing blanks. Positive primitive costs, exact macro realization and inductive closure imply arbitrarily long live prefixes; compatibility then extends these to every completion of each literal partial machine.

Files:
- `Raw132LDRunKernel.lean`: general inductive invariant/checker.
- `Raw132LDRunCert.lean`: concrete 242-state certificate and kernel reduction.
- `gen_ld_run_cert.py`: reproducible fixed-point construction.
- `Raw132LDRunBridge.lean`: local exact primitive transitions, blank-tail equivalence, live prefix theorem.
- `Raw132LDExactPair.lean`: final literal weighted Cover adapters.

Original-source run 46324858113 compiled the kernel, certificate and bridge, but failed on the final blank rewrite. Revision af1d85a corrected the adapter; the independent original-source audit [46326334942](https://github.com/FlareZ123/bb6/actions/runs/46326334942) completed successfully.

## Consuming the entire E0=1LD branch

Existing 1LC child accepted in 46311922666. All other nine sibling trees have been generated from the same pinned packed checker emitter (cut 5/6 respected). The complete input leaf roster is matched exactly by machine table and ID; 4,058,145 nodes, 87,271 open leaves: 82,905 NGram, 4,346 run42, 20 hard. The source-generation log has zero unmatched candidate leaves. See `LD-E1-generation.tsv` for per-child counts and discovery digests, `LD-residuals.tsv` for literal hard leaves. These counts are computational generation evidence, not a kernel accepted parent.

The exact hard bank is split into per-child modules so unrelated proof failures do not block independent source builds. Each declaration is explicitly typed against literal transition codes. The exact first-hole E1 interface at primitive step 6, with 14 immediate ordinary cycles and ten deep children, was accepted in [46358987697](https://github.com/FlareZ123/bb6/actions/runs/46358987697). The exact child source gates now all report success:

| E1 | Successful source run |
|---|---:|
|1LA|46359081089|
|1LB|46359085926|
|1LC|46311922666|
|0LE|46359075629|
|1LE|46495137218|
|1RE|46359115680|
|0LF|46325510529|
|0RF|46325506597|
|1LF|46359110153|
|1RF|46359091531|

The original 1LE run 46359105645 was cancelled; the later successful run 46495137218 supersedes it. The prepared `Raw132LDComplete.lean` consumes these exact ten declarations at weighted bound 100,000. The first dispatch of `raw132-ld-complete.yml` is [46599183207](https://github.com/FlareZ123/bb6/actions/runs/46599183207), with the table above and parent run 46358987697. The assembly checks source-run names, imports the actual proof objects and audits the transitive axiom profiles. Individual successful runs are not a substitute for this final join. If accepted, the resulting Cover discharges exactly E0=1LD of Raw132 (25^7 = 6,103,515,625 gross physical completions), not the full eight-hole Raw132 parent. Agent20 owns the wider Raw132 composition; deliver the final checked theorem to that owner rather than starting duplicate classification.
