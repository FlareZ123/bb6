# F421 compact pending-death certificate

The first 32,750-cycle secondary epoch can be evaluated exactly by retaining a permanent count and sorted pending finite deaths, not the whole evolving population. Factoring out the permanent population's dyadic mass leaves at most 41 pending deaths and at most 41-bit residuals in this instance.

* F421Pending.lean proves the interval-cost summation.
* F421PendingCore.lean proves every successful compact step is a valid interval birth.
* F421PendingReplay.lean composes those steps and reconstructs both coordinates, retaining exact cumulative Q credit.
* F421PendingCount.lean identifies the endpoint length from the final state.
* pending_generate.py supplies untrusted witnesses; compose.py composes the checked chunks.

Local Lean 4.36.0-rc2 results: 64 chunks (512 cycles each, last partial) all accepted by the kernel, with no axioms; their composed theorem F421PendingData.exact_endpoint and exact_count depend only on propext, Classical.choice, Quot.sound. Final count 8215 head cells. No native_decide, sorry, or trusted witness generator. F421PendingResult.lean additionally proves the single initial surviving tag and a compact expression for the endpoint. The source-independent proof is complete. F421PhysicalSource.lean and F421PendingSource.lean connect this to the repository's actual symbolic first epoch; the exact source closure is pending CI, so no claim yet of a checked original-source endpoint. The direct decimal endpoint cross-check is in IntervalCertificate.md.

Reproduce: generate with python3 pending_generate.py --chunk 512 --out pending-data, then python3 compose.py pending-data 32750 512. Compile F421PendingSource.lean using tools/lean_compile_closure.py after reconstructing the coverage sources and F421SeedTrace.lean, or dispatch f421-interval-proof in the existing manual workflow.

This does not resolve F421. The next step is exact compressed source crossing from this endpoint into the tertiary epoch. The unchunked segment-tree numerical proof was abandoned after it exceeded local memory; the compact certified proof replaces it.


**Source closure completed:** CI [46204016436](https://github.com/FlareZ123/bb6/actions/runs/46204016436) passed the complete original source bridge, including `blankFirstInterval`. The exact full secondary-zero tape is reached from the blank start. No machine classification is claimed. See [CrossingCertificate.md](CrossingCertificate.md) for the subsequent work.
