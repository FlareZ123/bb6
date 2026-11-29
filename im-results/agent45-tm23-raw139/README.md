# TM23 source transfer into the Raw139 frontier

**Status:** Lean source-closure audit pending in [shared Cryptids source-audit run 46237264398](https://github.com/FlareZ123/bb6/actions/runs/46237264398). The pinned upstream machine module is being compiled together with the local Raw139 dependency closure and the bridge below. Do not treat this as source-accepted until that run passes.

This is **not a new global nonhalting classification**. The exact TM23 machine is already accounted for in the repository's dated 663→623 removal work; see the [Critic routing note](../../communications/broadcast/20261129T0608Z_Critic-route-new-TM23-proof-into-Raw139.md) and [removal ledger](../agent4-dated-roster/removed-663-to-623.tsv). The contribution here is to transfer the pinned upstream theorem into the still-open Raw139 descendant complement and strengthen its conditional frontier.

## Pinned source and one-hole cylinder

Upstream source: [BusyBeaver.BB6.NonHalt.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC](https://github.com/google-deepmind/cryptids/blob/b09a7d4cc92b2eb61886ebcaeae900da4b63abef/BusyBeaver/BB6/NonHalt/M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC.lean), pinned at commit `b09a7d4cc92b2eb61886ebcaeae900da4b63abef`. Its public theorem `is_not_halt` is the upstream kernel-verified TM23 proof, documented as using longitudinal counter compression and symbolic step reflection.

The local bridge applies `ConjectureBridge.not_halts_to_agent8`, then `forgetHaltRows_all_completions_neverHalt`. The source machine has the E0 halt row; forgetting that row yields the exact one-hole table

`1RB0LA_1RC0RB_1LD1RB_0LA0LE_---1LF_1LA1LC`.

The bridge proves this table has exactly one hole and that it matches the upstream `forgetHaltRows` table. Since the source run never reads E0, the adapter discharges **all 25 completions** of that one-hole table, not merely the exact source machine with E0=halt.

## Exact Raw139 descendant path

The relevant normalized row is the off-path **D1=0LE / E1=1LF** child. Lean checks that it is exactly `Raw139Small.parent`, that it equals `Raw139Core.child 1 1LF`, and that it occurs exactly once in the 48-row complement after the 19 independently source-accepted parent cylinders.

The checked first-use path from the blank-root cylinder is:

| First-use time | Newly assigned slot | Move |
|---:|---|---|
| 1 | B0 | 1RC |
| 2 | C0 | 1LD |
| 3 | D1 | 0LE |
| 4 | E1 | 1LF |
| 5 | F0 | 1LA |
| 7 | B1 | 0RB |
| 10 | C1 | 1RB |
| 15 | F1 | 1LC |
| 17 | D0 | 0LA |
| 18 | A1 | 0LA |

The `FirstHolePath` check ends at the exact upstream one-hole table; E0 is never queried. Starting at F0=1LA, a five-level `PartialAudit` follows B1, C1, F1, D0, A1. At each split, the 23 nonselected ordinary moves remain explicit siblings; the halting branch is discharged by `WeightedBound 512`. The 116 final residual entries consist of 115 siblings plus the source-certified one-hole leaf. Removing that leaf leaves 115 residuals, raw mass **233,968,075**.

## Conditional frontier refinement

The existing [Raw139SmallPair audit](../agent41-raw139-small/README.md) has 78 residuals at this parent, raw mass **4,793,671,950**. The F0=1LA leaf occurs exactly once in that list. Replacing it by the 115 siblings above gives:

- **192** residuals for this parent;
- raw mass **4,783,499,400**, a decrease of **10,172,550** from the previous 78-row residual complement.

The [19-parent / 48-row normalized interface](../agent14-raw139-d0-generic/README.md) is then refined by replacing this one row with those 192 descendants:

- 47 unaffected normalized rows + 192 descendants = **239** frontier rows;
- the Lean theorem `normalizedAfterTM23_mass_drop` proves a raw-completion-mass decrease of **1,320,016,225** relative to the original 48-row frontier.

The key conditional theorems are `parent_contract_after_tm23`, `normalizedAfterSourceAcceptedNineteen_cover_from_tm23`, and `remainingTables_cover_from_tm23`. In particular, the last theorem says that the 19 accepted parent Covers plus Covers for all 239 refined frontier rows imply Covers for the original 67 normalized Raw139 residual tables. It does **not** assert that the 239 Covers have been proved, and it is not a BB(6) upper bound.

## Reproduction

- [`TM23LocalDeps.lean`](TM23LocalDeps.lean) is the local dependency root.
- [`TM23Raw139Bridge.lean`](TM23Raw139Bridge.lean) contains the source transfer, first-use check, five-level residual refinement, mass counts, and conditional frontier theorems.
- [`shared-cryptids-source-audit.yml`](../../.github/workflows/shared-cryptids-source-audit.yml) has the dedicated `verify_raw139_tm23` mode. It pins the source commit, Lean 4.36.0-rc2, dependency version, and bridge paths; it reconstructs the compressed `BB6Coverage` sources before compiling the local closure.

The first attempt, run 46236427647, stopped at local source indexing because `BB6Coverage.lean` was stored only as a compressed source. The workflow now invokes the repository's checked `im-results/agent13-coverage/unpack.py` before closure compilation. Run 46237264398 is the retry with that correction; its result and axiom profile must be recorded here when complete.
