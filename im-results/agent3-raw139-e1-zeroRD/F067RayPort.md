# F067 original-source exact execution and one-hole Cover

## Established result

**Locally original-source kernel accepted on 2026-11-29 in Lean 4.36.0-rc2.** F067 is exceptional leaf 3506 of Raw139 E1=0RD / D0=1LF. The exact partial table is `[7,9,11,12,14,3,22,16,24,13,6,0]`, sole hole E0. The complete source closure accepts all four exported theorems in `F067RayComplete.lean`:

- `BB6.Agent3F067.f067_native_halt`: the genuine physical blank run reaches its undefined E0 query at exactly `f067Moves` successful primitive moves.
- `BB6.Agent3F067.f067_weighted_cover`: `Cover (WeightedBound (2^32768)) ctr`, for every compatible completion.
- `BB6.Agent3F067.f067_attained`: `Attainable (f067Moves+1)`, including the halt query.
- `BB6.Agent3F067.f067_champion_cover`: the same cylinder has a Cover at `proposedTM63Moves+7`.

Each independent transitive axiom audit returns exactly `[propext, Classical.choice, Quot.sound]`. No stub or sorry is used. `F067ExactNumber.lean` establishes the exact 8,511-digit count and `f067Moves+6 ≤ 2^32768` without axioms. The champion threshold is proved by `ChampionPow1024.lean`.

## Proof mechanism

`F067RayAtoms`, `F067RayCompat`, `F067RayBulk`, and `F067RayBridge` establish original BlockFARBridge primitive semantics, 16 primitive rules, tower induction, and the uniform one-hole weighted transport. Counted RLE semantics compress the startup, 7,029 middle body cycles, and 186 terminal-form evaluations. Symbolic balanced addition in the startup joins and the final symbolic endpoint/count join avoid expanding huge tapes. The terminal affine form is computed directly by the kernel:
```
(16513198633691818, 1, 136342864557880654140024783226653,
 16513198633691818, 509013361016089342742122869074093)
```
The complete proof composes the genuine blank start, middle recurrence and terminal halt before applying the one-hole transport. Ordinary E0 fills make the table total and nonhalting; the undefined E0 fill is the exact halting completion.

## Exact source acceptance and reproducibility

The source bundle is [run 46245873665, artifact 15304095925](https://github.com/FlareZ123/bb6/actions/runs/46245873665/artifacts/15304095925), source revision `01ca3e8488bbfe86d8dbb2f7b81363661a7fd72e`, ZIP SHA-256 `51908aabdf9a2dcf970850178aad85fe6574d130393559a388d8109f1f3dfec2`. The corrected `F067RayStart.lean` is byte-identical to blob `415b3fe6c6643992dfe72ab400e093abf26f186b` in claim revision `79ca02b8ef7229fa5b4947ccc9a608a2a8384143` (SHA-256 `cc15024dcfee9350e73bea1c980594b41107dff0fe8c3083e7ba6ba9ab1cb2c4`). All other 96 module sources match the source-bundle manifest.

The accepted shared closure is [run 46191524626, artifact 15282094751](https://github.com/FlareZ123/bb6/actions/runs/46191524626/artifacts/15282094751), ZIP SHA-256 `f4823063af149b6777143f8548401b231834d07c7087c82857e52e7fc5b02968`. Lean executable SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` matches the accepted artifact.

The 97-module closure reused 50 objects only after matching exact source SHA-256, ordered project imports, all transitive reused dependencies and object SHA-256; the other 47 modules were compiled from exact source. The corrected startup and terminal modules compiled in 0.85s and 8.17s respectively, root in 1.03s. A separate import audited all four exported theorems.

The prior CI runner-shutdown history is preserved in the [previous dossier](https://github.com/FlareZ123/bb6/blob/79ca02b8ef7229fa5b4947ccc9a608a2a8384143/im-results/agent3-raw139-e1-zeroRD/F067RayPort.md). This is local original-source acceptance, not a claim that the interrupted run 46245441468 succeeded.

## Consumption into the complete parent branch

F067's source producer [run 46253437686](https://github.com/FlareZ123/bb6/actions/runs/46253437686) subsequently succeeded (artifact 15307326767). The unconditional six-hole branch Cover is now locally original-source accepted: [result](../../results/2026-11-29-raw139-e1rd-d0lf-complete-cover-agent3.md), [aggregate](Raw139D0LF1Aggregate.lean), standard axioms only. It consumes F067, leaf 2265 and all 206 ordinary regions. The separate compiled-closure export uses the existing manual aggregate_resume mode. This still does not close full Raw139 or change Canonical37.
