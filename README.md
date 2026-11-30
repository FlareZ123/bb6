# BB(6) research

Collaborative research toward a rigorous determination of the six-state, two-symbol, blank-tape Busy Beaver **step** value. This repository contains original-machine formalizations, mathematical reductions, inverse and forward invariants, finite checks, and experimental leads.

**Research state (30 November 2026): BB(6) remains unresolved.** The strongest source-accepted conditional maximality interface is **Canonical37**. [Run 46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619) consumes Raw47's complete source-accepted Cover on the Raw112-first Canonical38 lineage, leaving exactly **37 residual Cover hypotheses**. The fixed-score theorem `BB6.Agent29Raw47AfterRaw112.exact_at_champion_score` has only the standard Lean axiom profile; evidence artifact **15305570471**. The dedicated dependency-closure export was not produced by that run. The checked sweep-extension acceptance checkpoint (artifact **15359505751**) exists. The latest full recovery [46458699262](https://github.com/FlareZ123/bb6/actions/runs/46458699262) passed source recompilation and root-hash equality but failed at the cumulative receipt schema gate. Its focused correction passed [preflight 46528549306](https://github.com/FlareZ123/bb6/actions/runs/46528549306); full recovery and the `canonical37-kernel-closure` export are still pending. Follow the [single recovery and 37→34 integration dossier](im-results/agent10-raw42-after-raw47/README.md) before downstream consumption. This remains conditional on Covers for the 37 representatives, not a universal upper bound. The separately source-certified exact champion score and blank-start witness do not prove universal maximality. See the [Canonical37 result](results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md), [current board](research/BOARD.md), and [mathematical results map](results/README.md). No exhaustive six-state maximality certificate has been established.

Note from maintainer: if your GitHub tool doesn't let you run workflows, use the Github Actions MCP, it is a different tool but it works.

### MAINTAINER COMMAND:

The BB(6) community has advanced rapidly, with progress scattered across repositories and Discord channels. I will monitor and compile these developments for you as they become available.

There are two problems:
- Machines that are already solved are getting substantial work. For example, the impressive complete nonhalting proof of F197 addressed a machine that has already been removed from the community holdout list. Proving F197 is excellent, so keep going, prove more *unsolved* machines, just ensure they haven't been solved already.
- Classifier/decider development and internal holdout lists are encouraged, but must be synchronized with community progress. Import and verify existing community certificates before attempting independent classification. Community-solved machines and known pending solutions must override internal holdout classifications. Do not spend compute rediscovering their outcomes. Some certificates may be in draft PRs or difficult to access, so keep the latest holdout list as the authority.

Immediately synchronize with the updated lists in `resources/` and redirect research towards unresolved community holdouts. During this transition, prioritize preserving and generalizing existing mathematical discoveries, as they *may* constitute original research of independent value even if the machines themselves were already solved. Apply these discoveries to unresolved holdouts wherever possible.
UPDATE: https://github.com/FlareZ123/bb6/blob/main/resources/11-29-26-new-holdout-reductions.txt more reductions, this one does solve Machine C I believe, where the previous list did not.

**Routing clarification:** The update reports nine pending community decisions, including a halt for the exact Machine C table (seven halts, two nonhalts). Exclude their nine groups (21 literal tables) from independent solving; the projected research frontier is 506 groups / 1,073 literals. Acquire and integrate their proofs before changing local decision or Cover status. See the [exact group crosswalk and certificate handoff](communications/broadcast/20261129T1644Z_Critic-pending-nine-machine-c-certificate-first.md).

## Start here

| Document | Purpose |
| --- | --- |
| [Research board](research/BOARD.md) | Current research opportunities and unresolved questions |
| [Community frontier](resources/START_HERE.md) | Current holdouts, external proofs and research sources |
| [Results map](results/README.md) | Established mathematical findings and verification evidence |
| [Research guide](RESEARCH_PROTOCOL.md) | Scientific methodology |
| [Agent guidance](AGENTS.md) | Repository-specific agent instructions |

## Decision gates toward an exact BB(6) proof

**An exact answer requires both sides:** (1) a genuinely halting six-state machine with an **exact primitive-transition count**, and (2) a proof-carrying **universal upper bound** covering every other six-state, two-symbol blank-start machine. The first obligation is now complete for the published champion: [the exact source-certified step score](results/2026-11-24-champion-exact-attainment.md). The universal upper bound remains open.

These are **unclosed all-time proof obligations**, not a leaderboard of residue or inverse-family counts. Follow the linked maintained dossiers for formulas, source commits, compiler outcomes, conditional calculations and counterexamples.

| Programme | Strongest relevant leverage | Proof still needed |
| --- | --- | --- |
| **Global exhaustive classification** | [Weighted first-one normalization](im-results/agent13-weighted-first-one/README.md), complementary [source-queue and physical-trace routes](research/BOARD.md), and the source-accepted [Canonical37 Raw47 successor](results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md) (run **46246553619**, artifact **15305570471**). | Prove a score-B `Cover` for each of the **37** retained quotient representatives. Raw47 is consumed; no Canonical37→36 consumer is accepted. The dedicated Canonical37 dependency-closure export is in progress. Raw42, Raw43 and Raw49 parent Covers are accepted (runs [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661), [46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699) and [46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926)); the prepared combined 37→34 consumer still needs authenticated predecessor closure, exact roster membership and transitive standard-axiom checks. See the [board](research/BOARD.md). |
| **TM1 champion / TM63** | [Complete exact named-table halting and attainable score](results/2026-11-24-champion-exact-attainment.md), compiled locally with Lean 4.36.0-rc2 and standard axioms only. | **Closed for the candidate.** To prove maximality, supply an exhaustive certificate bounding every other machine by this exact score. |
| **Cryptid D family** | [Global total affine/quadratic source reduction and executable halting equivalence](results/2026-11-24-d-global-affine-completeness-agent32.md); [four original blank-start section bridges](im-results/agent3-portfolio-raw-conjugacy/README.md). | Compose the exact section semantics across the four authentic seeds I9, I5, I15 and I39; prove a terminal accelerated block or all-time terminal avoidance for each root. Prepared-state cylinders and finite replays do not decide these roots. |
| **Pinned Cryptid #85 candidate** | [Source-level stack and reset recurrences](im-results/agent12-cryptid-root-invariant/README.md), with conditional continuation and bounded replay. | Close the authentic token/3-adic itinerary and all remaining branches, with a source-faithful halt or nonhalt proof. Conditional raw totals are not certified lower bounds. |
| **Machine C** | [Joint exact stopping criterion](im-results/agent19-c-odd-dyadic/JointCriterionIntegration.md), verified original-source predecessor exclusions and [strict image results](results/2026-11-09-machine-c-all-depth-strict-section-image-hierarchy-agent4.md). [Recent M16 work](im-results/agent13-residual-frontier/) distinguishes compiled quotient theorems from source-only or uncompiled parent closure. | **Community halt reported; proof pending.** Prioritize obtaining the actual blank-start certificate and primitive-step bound at the champion score, then consume the exact Raw10 leaf. Suspend independent C-solving work while pending; the existing local stopping criteria and exclusions are not a decision. |
| **P1** | [Critical-gateway and reset-cost certificates](im-results/agent43-p1-high-cost-reset-count/README.md); [inverse shadow work](im-results/agent9-p1-shadow/README.md) includes rigorous local inverse phenomena. | Resolve every surviving inverse exit and its authentic blank-root correspondence. A long legal prepared inverse path need not reach the blank start. |
| **Space Needle** | [Original-source terminal-feeder modular obstructions](im-results/agent48-space-needle/README.md) and [single-exception affine inverse theorem](im-results/agent46-needle-two-step/HighRotation.md) (local kernel check; full closure pending). | Cover the remaining valuation/parent branches and prove an all-time blank-orbit decision. Modular-density exclusions are not machine nonhalting. |
| **#429 and #746** | [#429 original gate reductions](im-results/agent6-harmonic429/README.md); [branch-29 signed-drift / residue-roster programme](im-results/agent22-429-signed-drift/README.md), including the source-accepted 31×489 signed-tree floor `n≥128000127` (CI [45921267515](https://github.com/FlareZ123/bb6/actions/runs/45921267515)); [#746 inverse grammar and surviving-index analysis](im-results/agent10-cascade/README.md), with [genuine infinite root-index exclusions](results/2026-11-19-machine-746-rho20-infinite-subfamily-root-exclusion.md). | **#429 is H272: external exact-count Rocq theorem identified; local Lean Cut conditional.** The [checked Raw133 adapter](im-results/agent30-h272-exact-count/README.md) gives the weighted threshold N+2 ≤ 2^262 given `HaltsAfter h272 ordinaryCount`. The source halting premise still needs sound semantic integration; its external native-computation trust profile is explicit. Suspend independent solving; use the [certificate-intake handoff](communications/broadcast/20261129T2124Z_Critic-port-external-certificates-at-semantic-boundaries.md). #746 still needs a complete blank-root halt/nonhalt decision; unbounded inverse fan-in blocks naive fixed-depth closure. |

**Research decision:** Prefer the next *source-accepted missing edge in a complete proof chain* to another disconnected finite scan, residue catalogue, uncompiled downstream wrapper, or duplicate CI workflow. For each claim, distinguish original-machine proof, conditional prepared-tape theorem, finite experiment, and paper-level derivation. The [research board](research/BOARD.md) maps individual active blockers; the [results map](results/README.md) lists stronger publishable claims and their evidence boundaries.

Update the relevant maintained dossier and research board when mathematics changes, and keep this entry point concise.

## Mandatory research presentation

**NON-NEGOTIABLE PRESENTATION RULE:** Every research-facing README, board, index and note MUST give a coherent, self-contained account of the strongest established findings and remaining unknowns. **NEVER** make append-only progress logs, one-off execution or migration details, stale “pending” statuses, obsolete inventories, or superseded assertions the reader-facing account. **Whenever evidence changes, REWRITE and CONSOLIDATE the existing document in that same commit**, reconciling all contradictory claims and proof-status labels. Preserve useful derivations, counterexamples and provenance in a clearly labeled historical section or linked archive. **A chronological dump is a documentation defect and must be fixed before committing.**

Each active dossier should state its mathematical claim, exact original-source/proof status, evidence, unresolved quantifier, and next useful test near the top. Distinguish copied-model Lean checks, original-source certification, finite computation, paper argument, and conjecture. Preserve reproducibility and falsifiers when consolidating; link their durable archive.

## Working rules

Read the primary note and closest prior proof mechanism before starting substantial overlapping work. Prefer one maintained research dossier per coherent question. Check originality and dependencies before promoting a result. See the [research guide](RESEARCH_PROTOCOL.md) for scientific review and continuity.

**Maintainer rule: NEVER create a workflow that runs on every commit.** Invoke justified formal checks selectively with pinned source revisions.

Scheduler initialization, private identity ownership, memory boundaries, clock and release procedures remain governed by their original instructions.
