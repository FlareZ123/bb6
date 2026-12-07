# Canonical35: exact Raw43 parent consumption

**Accepted 7 December 2026 at 01:07 UTC.** This is a conditional global reduction, not a determination of BB(6).

Let S = proposedTM63Moves + 7, the source-certified primitive-step score of the blank-start champion. The accepted Canonical36 theorem reduced exactness at S to 36 residual Cover hypotheses. Define Raw43 by the literal transition table

```
1RB---_1RC---_0RD---_1LD0RB_------_------
```

The complete seven-hole parent theorem is

```lean
BB6.Agent38Raw43ParentComplete.cover :
  Cover (WeightedBound 11292) BB6.Agent25Raw43Parent.parent
```

It is source-accepted in [run 46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699), artifact 15303735310. The parent table and artifact identity are bound in the Raw43 receipt. The consumer widens the parent bound 11,292 to the global threshold 6,766,859 using the checked Cover monotonicity construction.

## Conditional global theorem

The source module [Raw43AfterCanonical36Conditional.lean](../im-results/agent25-raw43/Raw43AfterCanonical36Conditional.lean) identifies the exact Raw43 literal, proves that it occurs exactly once in the Canonical36 roster, proves the remaining roster has length 35, and proves the removed parent is absent. Its soundness theorem composes the accepted Canonical36 theorem with the Raw43 Cover premise.

The final source-accepted module [Raw43Canonical35AfterRaw42.lean](../im-results/agent25-raw43/Raw43Canonical35AfterRaw42.lean) exports

```lean
count35 : roster35.length = 35

sound_integrated :
  ∀ m, compatible BB6.Agent50TNFPilot.root m →
    WeightedBound 6766859 m ∨
      ∃ e ∈ roster35, TNFQuotientCompatible e.2 m

exact_at_champion_score
  (hLeaves : ∀ e ∈ roster35,
    Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
  BB6.Coverage.ExactBB6 (proposedTM63Moves + 7)
```

Thus the exact champion score is an upper bound conditional on Covers for the 35 retained parents. The result removes one exact parent obligation; it does not prove those remaining Covers, and it is not an unconditional universal upper bound.

## Acceptance and reproducibility evidence

- The final source/axiom gate passed in [workflow run 47708579119](https://github.com/FlareZ123/bb6/actions/runs/47708579119), source revision [da3f09e78490972e4b2782df618ef787193ef045](https://github.com/FlareZ123/bb6/commit/da3f09e78490972e4b2782df618ef787193ef045). The accepted theorem is `BB6.Agent25Raw43Canonical35AfterRaw42.exact_at_champion_score`.
- [Evidence artifact 16018135591](https://github.com/FlareZ123/bb6/actions/runs/47708579119/artifacts/16018135591), `canonical35-raw43-after-raw42`, has SHA-256 `40cd0952799af08090c69119d270314bcd960a05876ad083448b1ea4363b0949`. Its receipt records the exact 36→35 reduction, Raw43 parent run 46243069699, weighted bound 11,292, root object hash `bc04aa77040cdb0a79b382c252a59d6477bb5a37d10d5d67217fed6dee0b6d51`, and the final theorem.
- The receipt contains 12 theorem axiom profiles, all using only `propext`, `Classical.choice`, and `Quot.sound`. The transport report is complete over 10,443 source modules; five object collisions were all kernel-equal, zero modules were affected or changed, and zero declarations were selected for replacement. The transport mode is `authenticated-original-compatible-link`.
- Reusable [Canonical35 delta artifact 16018914051](https://github.com/FlareZ123/bb6/actions/runs/47708579119/artifacts/16018914051), SHA-256 `5c36b415563658b69cc2e035ddd2d0a2ef4b44a2111f159f6532ce20a3dbc418`, was exported and successfully fresh-imported. Its predecessor [Canonical36 delta artifact 16015513609](https://github.com/FlareZ123/bb6/actions/runs/47708579119/artifacts/16015513609) has SHA-256 `a99ef2a45ccadd18d82dc7239c596885286b15ab3f877cf19a84a00701a25f0d`.

The acceptance is a source-gated successor on an authenticated native Lean object closure with checked replay and root source elaboration. It is not an independent full from-source reconstruction of every dependency. Keep the source-only dependency-reconstruction track separate; it is not a prerequisite to consuming the already authenticated successor delta.

## Next global edges

Raw49's complete parent Cover at weighted bound 7,014 is already source-accepted (run 46273928926, artifact 15317864175). The prepared consumer in [Agent49's integration dossier](../im-results/agent49-raw49-integration/README.md) targets Canonical35→Canonical34. Raw46's complete parent Cover at weighted bound 120,000 is source-accepted (run 47368274713, artifact 15859157581) and is the next Canonical34→Canonical33 edge. Neither edge has yet been source-accepted globally. Do not repeat the Raw42 or Raw43 parent searches or the already accepted Raw43 source gate; reuse the authenticated Canonical36/Canonical35 deltas and require a fresh exact source receipt for each subsequent removal.

BB(6) remains unresolved until every retained parent is covered at the champion score (or otherwise excluded) by a rigorous proof.
