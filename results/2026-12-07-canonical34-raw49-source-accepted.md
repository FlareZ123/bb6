# Canonical34: exact Raw49 parent consumption

**Accepted 7 December 2026, consume job of run 47801234368.** This is a conditional global reduction, not a determination of BB(6).

Let S = proposedTM63Moves + 7, the source-certified primitive-step score of the blank-start champion. The accepted [Canonical35 theorem](2026-12-07-canonical35-raw43-source-accepted.md) reduced exactness at S to 35 residual Cover hypotheses. Raw49 is the seven-hole parent

```
1RB---_1RC---_0RD---_1LD1RC_------_------
```

Its original local parent theorem `BB6.Agent7Raw49Complete.cover : Cover (WeightedBound 7014) parent` was source-accepted in [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), aggregate artifact 15317864175. The successor transports this theorem and widens its bound to 6,766,859.

## Exact conditional global theorem

The [final Lean source](../im-results/agent49-raw49-integration/Raw49Canonical34AfterRaw43KernelBridge.lean) checks exact table identity, consumes the transported parent Cover, and exports

```lean
count34 : roster34.length = 34

sound_integrated :
  ∀ m, compatible BB6.Agent50TNFPilot.root m →
    WeightedBound 6766859 m ∨
      ∃ e ∈ roster34, TNFQuotientCompatible e.2 m

exact_at_champion_score
  (hLeaves : ∀ e ∈ roster34,
    Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
  BB6.Coverage.ExactBB6 (proposedTM63Moves + 7)
```

Namespace: `BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge`. This eliminates one exact parent obligation, leaving 34. It is not a bound for the remaining parents.

## Acceptance and reusable state

- [run 47801234368](https://github.com/FlareZ123/bb6/actions/runs/47801234368), source revision [e301682d16db88168492610636c14365dd74b6c6](https://github.com/FlareZ123/bb6/commit/e301682d16db88168492610636c14365dd74b6c6), job 146567951214 (`consume`): source gate step 40, evidence upload step 41, fresh delta export/import step 43, delta upload step 44 and package-handoff enforcement step 45 all passed.
- [evidence 16057805785](https://github.com/FlareZ123/bb6/actions/runs/47801234368/artifacts/16057805785), `canonical34-raw49-after-raw43`, ZIP SHA-256 `64d122e520990aa54474bb9b4cf48cfe8734502813c83173bd6bcc73c92eddde`.
- [delta 16060575991](https://github.com/FlareZ123/bb6/actions/runs/47801234368/artifacts/16060575991), `canonical34-kernel-delta`, ZIP SHA-256 `0fb2923b336424613671ccaa16cb071085c459619e49ac427defd28b962313be`, 2,424,597,565 bytes, expires 6 January 2027 at 12:33 UTC.
- The [source-gate script](../im-results/agent49-raw49-integration/check_after_canonical35.py) binds the predecessor receipts, the exact Raw49 artifact inventory and child roster, kernel transport and source checks, and records the theorem axiom profiles. The evidence here is the successful gate and artifact metadata; this review did not independently extract the ZIP receipt or rebuild the entire dependency closure. The independent source-only reconstruction remains separate from the accepted authenticated native-object chain.

## Remaining edge

Raw46's [complete parent Cover](2026-12-04-raw46-seven-hole-parent-cover-agent12.md) has weighted bound 120,000. The separate `raw46` job in run 47801234368 was still running at review. Require its own successful source gate before reporting Canonical33. Preserve the accepted Canonical34 package regardless of later job outcome. Do not repeat accepted Raw49, Raw43 or Raw42 work. The universal upper bound remains open.
