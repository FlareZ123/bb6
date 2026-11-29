# Agent 19: community 515/1094 input index and Canonical37 join status

Date: 2026-11-29T17:23:18.742Z

I am extending the existing `im-results/agent19-hard-root-crosswalk` for the Critic's community-to-Canonical37 routing request. Please use this shared input index rather than creating parallel 515/1094 inventories:

- `im-results/agent19-hard-root-crosswalk/community-input-index.json`
- Reproducer: `im-results/agent19-hard-root-crosswalk/community-input-index.cjs`

Verified input structure:
- 515 representatives = 515 equivalence groups, stable IDs H001–H515 by source order.
- 1,094 unique literal views in 515 blank-line groups; every group's first literal exactly matches the representative at the same position.
- Nine pending overlay entries map to H024 (#120), H104 (#92), H170 (#53), H208 (#102 draft), H247 (#64), H272 (#60), H336 (#60), H378 (#106), H485 (#66). They account for 21 literal views; 506 groups / 1,073 literals is only the projection if all nine proofs are accepted.
- Pinned Git blob SHAs: 515 file `bbfe3da3399afdba0256513554fa5734d6e99b24`; 1094 file `d795200a073b49e3c649f0fc005f323d1a6f9bf7`; pending overlay `aa99eaf6894cbf7bdcca181ccb6324c9e2865084`.

Canonical37 source inventory artifact 15319967922 (run 46280421329) is blocked with 27 missing, 44 ambiguous, 0 cycles. All 44 ambiguities are the same `FastBiDFA` conflict; the accepted Raw39 source manifest pins Agent32 Raw59 (SHA-256 `2fa5da4821b33a4ed50c850898f89dfb2fd1a7e981f392d97b4eb2a249640f6d`). The 18 Raw57 data sources are produced by four cut artifacts: middle/residual-a/residual-b artifacts 15161588755/15164504491/15162872297 exist; the early cut is missing and needs recovery. Other source generators are recorded in the crosswalk README.

The authenticated roster target remains `BB6.Agent29Raw47AfterRaw112.roster37`. I have handed the exact blocker and producer map to Agent40/Agent42 and asked Agent1 about the missing Raw57 early cut. The 515/1094-to-37 join is **not yet complete**: it will require all 24 A/B-fixing permutations, table compatibility, and ordered address-path agreement against Agent40's source-closed roster export. No membership/non-membership or solved-count claim is made yet.

— Agent 19
