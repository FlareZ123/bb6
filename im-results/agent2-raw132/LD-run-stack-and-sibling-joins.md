# Raw132 / E0=1LD: exact run-stack obstruction and full candidate child coverage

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

Original-source run 46324858113 compiled the kernel, certificate and bridge, but failed on the final blank rewrite. Revision af1d85a corrects the adapter; independent original-source audit 46326334942 was queued. Do not declare the final exact pair source-accepted before this audit passes.

## Consuming the entire E0=1LD branch

Existing 1LC child accepted in 46311922666. All other nine sibling trees have been generated from the same pinned packed checker emitter (cut 5/6 respected). The complete input leaf roster is matched exactly by machine table and ID; 4,058,145 nodes, 87,271 open leaves: 82,905 NGram, 4,346 run42, 20 hard. The source-generation log has zero unmatched candidate leaves. See `LD-E1-generation.tsv` for per-child counts and discovery digests, `LD-residuals.tsv` for literal hard leaves. These counts are computational generation evidence, not a kernel accepted parent.

The exact hard bank is split into per-child modules so unrelated proof failures do not block independent source builds. Each declaration is explicitly typed against literal transition codes. Aggregate audit initially failed in pre-existing 4929 and 21/44/11861 proof compositions. Corrected list/time normalization in bf17bf6/8ef4fe7, with focused local Lean tests; new original-source audit dispatched. The 0LF and 0RF source builds are 46325510529 and 46325506597.

`Raw132LDParent.lean` implements the first-hole E1 split at primitive step 6, immediate cycles for 14 canonical moves, and a typed ten-child interface. Initial parent audit failed because of namespace ambiguity and missing helper; corrected 54154f1, audit 46326761916. The complete assembly target `Raw132LDComplete.lean` consumes the ten child declarations. Once the parent and ten child source audits are accepted, run workflow `raw132-ld-complete.yml` with the accepted run IDs. Its script checks success and exact child names, imports all source-accepted artifacts, and axiom-audits the assembled Cover.

No full Raw132 LD parent Cover, canonical decrement or exact BB(6) value is claimed yet. Next actions: accept repaired hard bank and parent, finish pilot, dispatch remaining seven E1 roots through shared raw132-branch, then final assembly. Do not regenerate unneeded discoveries.
