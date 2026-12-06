# Canonical36: exact Raw42 parent consumption

**Accepted 6 December 2026, 22:03:50 UTC.** This is a conditional global reduction, not a determination of BB(6).

Let \(S=\mathrm{proposedTM63Moves}+7\), the source-certified score of the blank-start champion. The previous Canonical37 theorem reduced exactness at S to 37 residual Covers. Define Raw42 by the literal transition table

```
1RB---_1RC---_0RD---_1LD0LB_------_------
```

The independently accepted twelve-child parent composition [run 46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661), artifact 15289220212, proves `BB6.Agent17Raw42AcceptedParent.cover_100006`. Its weakened bound 6,766,859 is `cover_global`. The exact membership and removal module checks that Raw42 occurs exactly once in the Canonical37 roster, has the normalized initial transition, and is absent from the remaining roster of length 36. It uses the established quotient-preserving removal theorem, not an unweighted count or an enumeration heuristic.

The [final Lean source](../im-results/agent10-raw42-after-raw47/Raw42Canonical36AfterRaw47.lean) composes the literal identity with the transported complete parent theorem. Its principal conclusions are:

```lean
count36 : roster36.length = 36
p42_cover : Cover (WeightedBound 6766859) p42
sound_integrated :
  ∀ m, compatible BB6.Agent50TNFPilot.root m →
    WeightedBound 6766859 m ∨
    ∃ e ∈ roster36, TNFQuotientCompatible e.2 m
exact_at_champion_score
    (hLeaves : ∀ e ∈ roster36,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7)
```

The underlying score threshold and actual blank-start witness come from the accepted predecessor. The final theorem therefore preserves the lower-bound witness and reduces the universal upper-bound task to the exact 36 remaining parent hypotheses. It is not an unconditional exactness theorem. The 37→36 count is a count of residual proof obligations, not a count of individual machines or a percentage estimate of difficulty.

## Acceptance evidence and reproducibility scope

- [Exact source-gate run 47704370859](https://github.com/FlareZ123/bb6/actions/runs/47704370859), job 146255671428, step `Authenticate and consume Raw42 on Canonical37` completed successfully at 22:03:50 UTC. Source revision [146aa5e5b6e2bb6b1e99ea02f9ef7a717d236861](https://github.com/FlareZ123/bb6/commit/146aa5e5b6e2bb6b1e99ea02f9ef7a717d236861). The acceptance script requires successful elaboration and axioms restricted to propext, Classical.choice and Quot.sound, including the exact-score theorem.
- [Acceptance artifact 16012236004](https://github.com/FlareZ123/bb6/actions/runs/47704370859/artifacts/16012236004), `canonical36-raw42-after-raw47`, SHA-256 of archive `41864c9abc814d1beb413d4099dbac94433d23ea6096221609a6975b951bafe8`. The artifact was successfully uploaded independently of later packaging failure.
- Authenticated predecessor [run 47650270651](https://github.com/FlareZ123/bb6/actions/runs/47650270651), artifact 15989581002; accepted checkpoint for all 23 Raw42 replay chunks [run 47690325528](https://github.com/FlareZ123/bb6/actions/runs/47690325528), artifact 16008594017, independent manifest SHA-256 `76cad3824c83507bbd7ca872d2ef38c7a0fab3dd90e739f937422b4c68b3cf3e`.

The acceptance is a source-gated successor on an authenticated native Lean object closure with checked replay. It is not an independent, complete from-source reconstruction of all dependencies. The workflow's overall failure status reflects a subsequent reusable-delta export and checkpoint metadata error, not failure of the accepted source theorem. Reusable packaging and the independent source graph remain separate tasks; see the [integration dossier](../im-results/agent10-raw42-after-raw47/README.md). Raw43, Raw49 and Raw46 are locally closed but not yet globally consumed.
