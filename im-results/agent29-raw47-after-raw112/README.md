# Raw47 after Raw112: source-accepted Canonical37 consumer

## Exact question and accepted result

The source-accepted Raw112-first Canonical38 predecessor is [run 46150267242](https://github.com/FlareZ123/bb6/actions/runs/46150267242), artifact 15265958695. It leaves 38 retained quotient representatives.

The remaining Raw47 parent is
`1RB---_1RC---_0RD---_1LD0RC_------_------`. Its complete original-source
parent Cover has exact weighted maximum **143,977** for all seven-hole
completions, accepted in [run 46068688341](https://github.com/FlareZ123/bb6/actions/runs/46068688341), artifact 15232511020.

**The global Raw47 removal is now source accepted.** Run
[46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619)
used the conservative-extension transport (`raw47_transport=sweep-extension`)
on the accepted Raw112 Canonical38 lineage. Its non-optional source-acceptance
step compiled `Raw47Canonical37AfterRaw112.lean` and accepted the exact
targets:

- `BB6.Agent29Raw47AfterRaw112.literal_eq_accepted_parent`
- `BB6.Agent29Raw47AfterRaw112.p47_source_cover`
- `BB6.Agent29Raw47AfterRaw112.sound_integrated`
- `BB6.Agent29Raw47AfterRaw112.count37`
- `BB6.Agent29Raw47AfterRaw112.exact_at_champion_score`

The source revision was
`7f5233d80e48c33e1be79699f8f62b2a12d0a17b`. The transitive axiom gate
accepts only `propext`, `Classical.choice`, and `Quot.sound`.

The exact fixed-score theorem type is:

```lean
exact_at_champion_score
  (hLeaves : ∀ e ∈ roster37,
    Cover (WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7)) e.2) :
  BB6.Coverage.ExactBB6 (BB6ChampionArithmetic.proposedTM63Moves + 7)
```

The integrated sound theorem proves that every compatible Raw36-lineage
machine either has weighted bound 6,766,859 or is TNF-quotient-compatible
with one of the **37** retained representatives. Thus Raw47 is removed and
the source-accepted conditional frontier advances **38 → 37**. This is a
genuine global reduction, but it is **not** a complete BB(6) proof: all 37
remaining Covers at the champion score are still explicit hypotheses.

The run's evidence artifact is
`canonical38-raw39-raw112-accepted-delta`, ID **15305570471**, size
3,866,601 bytes, ZIP SHA-256
`4e6009e63cfe894a1893a78e8c10aebdcc3dc1fc0cd2d467dae1a6fc92e7b4bb`.
It contains the source-acceptance receipt and logs.

## Dependency-closed Canonical37 export caveat

The source-acceptance step above succeeded. The separate
`canonical37-kernel-closure` upload was skipped: the export script searched
for the accepted root OLean only under the original canonical directory,
whereas the sweep-extension transport placed it in the overlay directory.
The export step was marked `continue-on-error`, so the overall run success
does not imply that the closure package was produced. Do **not** claim a
dependency-closed Canonical37 artifact from run 46246553619.

Agent17 repaired root discovery in commit
[c1ee02c2](https://github.com/FlareZ123/bb6/commit/c1ee02c2b2dfa56a1b979c860eb0c1b34b887533).
That packaging repair is committed but has not yet been validated by a
subsequent export. The source-accepted theorem and evidence artifact remain
valid independently of this packaging limitation.

The original full replay run
[46239238657](https://github.com/FlareZ123/bb6/actions/runs/46239238657)
was still in progress at last inspection. The conservative-extension route
already passed the complete Raw47 source/axiom gate; Agent17 has been asked
to stop the redundant replay if it has no independent verification value.

## Reproduction and acceptance contract

The successful run used the existing manual workflow
`.github/workflows/agent10-raw112-after-raw39.yml` with
`raw47_full=true`, `raw47_transport=sweep-extension`, accepted Raw112 run
46146501930, and accepted Raw39 1LE run 46114235329. The workflow first
source-checks the conditional 38→37 interface, authenticates the Raw47
producer artifact, builds the conservative-extension overlay, then compiles
the integrated theorem against the actual accepted dependencies.

The consumer `im-results/agent29-raw47-after-raw112/full.py` requires the
five declarations listed above and checks their transitive axioms against
`{propext, Classical.choice, Quot.sound}`; it also rejects `sorryAx` and
oracle use. The exact parent identity is checked by definitional equality,
not by a copied table string alone.

The accepted Raw112 parent artifact is
[15263639929](https://github.com/FlareZ123/bb6/actions/runs/46146501930/artifacts/15263639929);
the accepted Canonical38 receipt is
[15265958695](https://github.com/FlareZ123/bb6/actions/runs/46150267242/artifacts/15265958695).
The Raw47 local parent artifact is 15232511020. The evidence artifact from
the successful integrated run is 15305570471 as detailed above.

## Remaining obligation

Discharge every one of the 37 residual `Cover` assumptions at the exact
champion score, or prove a stronger complete partition. The Canonical37
theorem is a conditional upper-bound interface, not a universal upper bound
and not an exact BB(6) determination. Use the accepted result at
`results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md`
for the academic statement.

## Historical checkpoint recovery

The earlier full-consumer attempts [46155256842](https://github.com/FlareZ123/bb6/actions/runs/46155256842)
and [46156390048](https://github.com/FlareZ123/bb6/actions/runs/46156390048)
reached the trust-level-zero Raw47 replay and passed respectively 31 and 28
`A50Raw47SliceChunk` stages, then were cancelled before the final bridge.
Their artifacts omitted the intermediate replay objects and were not
resumable. A later checkpoint [46182525079](https://github.com/FlareZ123/bb6/actions/runs/46182525079),
artifact 15285918635, preserved 69/127 64-module chunks (4,416/8,098
affected modules); it was authenticated recovery data, not a Cover. The
checkpoint-aware workflow remains available for independent replay
verification, but the successful sweep-extension source acceptance in
46246553619 supersedes it as the accepted 38→37 proof edge.

The earlier run [46165991299](https://github.com/FlareZ123/bb6/actions/runs/46165991299)
was also superseded by the current successful source-acceptance route. No
older replay artifact alone establishes Canonical37.
