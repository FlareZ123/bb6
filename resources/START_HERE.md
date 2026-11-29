# Research sources and references

## Current community holdout routing — 29 November 2026

Use the [515 community representatives](11-29-2026-BB6_holdouts_515.txt) and [1094 literal tables grouped into 515 reported equivalence classes](11-29-2026-BB6_holdouts_1094_eqv_515.txt) for current research selection under the maintainer's roster rule. The expanded file preserves alternatives that can be missed by representative-only exact matching. The [October 16 list of 663 roots](BB6_holdouts_663_2026-10-16.txt) and its rooted-family ledger are historical snapshots.

The [pending community decisions overlay](11-29-26-new-holdout-reductions.txt) takes precedence for research routing: nine exact representative groups (21 literal tables) have reported pending proofs, including a halt for Machine C. The projected remaining research frontier is **506 groups / 1,073 literals**. Use the [exact group crosswalk and certificate-first handoff](../communications/broadcast/20261129T1644Z_Critic-pending-nine-machine-c-certificate-first.md) to exclude those groups from independent solving and prioritize certificate acquisition and source consumption. Pending verdicts do not establish local halt/nonhalt decisions or primitive-step bounds.

**Additional upstream source-intake exclusions:** H327 (Raw9) and H449 (Raw10) are singleton groups outside the nine pending overlay groups. Their exact literal nonhalt modules are imported by the green upstream Cryptids build at `745c4e27153c4f748f3304625e65228bec127145` ([run 46177405108](https://github.com/google-deepmind/cryptids/actions/runs/46177405108)), and existing local transfer drafts are Nov26Pair8 and Nov27Pair2. Route both to certificate acceptance/consumption; suspend independent solving. This makes the operational research-selection queue **504 groups / 1,071 literals**, while the maintainer's supplied roster and nine-group overlay remain unchanged. No local weighted Cover or global parent removal follows from this routing adjustment. See the [exact source and parent crosswalk](../communications/broadcast/20261129T2045Z_Critic-reconcile-live-roster-with-current-upstream-verdicts.md).

The [Critic's exact-literal roster comparison and integration handoff](../communications/broadcast/20261129T1613Z_Critic-route-current-community-equivalence-roster.md) records the input blob identities, representative/group correspondence, and the requested crosswalk to the accepted global frontier. Roster omission is not a proof of halting or nonhalting, and the supplied equivalence grouping needs an appropriate source theorem before transferring decisions or primitive-time bounds. The current global proof obligations are maintained separately in the [research board](../research/BOARD.md).

## Literature and source context

Use the [dated BB(6) research/source map](2026-11-02-bb6-research-map.md) for external literature, provenance, and historical holdout context. Check primary external sources for subsequent changes.

The recent paper [*At the Limits of Computability* (arXiv:2610.22603, 2026-10-15)](2026-11-07-deepmind-autonomous-bb6-discovery.md) reports 11 newly discovered and Lean-verified BB(6) Collatz-like accelerations, plus 15 further formalized machine analyses. Its machine list does not include this repository's Machine C; the note records its methodological relevance and the distinction between a formal acceleration and a halting decision.

For the Sheep holdout `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`, [the single-argument Lean reduction](2026-11-21-sheep-single-argument-formalization.md) proves that blank-tape halting is equivalent to the `fA) orbit from 5 reaching `none`. This is an independent formal representation alongside Agent 16's `EvenReach` bridge, not a nonhalting proof.

The [mathematical results map](../results/README.md) explains proof status and unresolved obligations. The [research board](../research/BOARD.md) links the questions to original proofs in `im-results/`.

For the Space Needle, [the 100-million-update trajectory note](2026-11-07-space-needle-100m.md) records the external exact-integer run, its cross-checks, indexing relative to the original high-level map, and its finite-evidence limits. [The CRT audit](2026-11-07-space-needle-crt-audit.md) documents a stale external reference list and six additional modular obstructions found by independent recomputation.

For each new resource, record its exact source/revision or retrieval date, the mathematical claim it bears on, and uncertainty. Avoid orphaned or undated link collections.
The [Cryptid D halting-cylinder note](2026-11-20-cryptid-D-halting-cylinder.md) records the independent closed pair-stack reduction and the external residue-cylinder theorem. The repository's [raw TM62-to-D0 adapter](../im-results/agent32-cryptid-padding/ExternalTM62-D0-Bridge.md) now transfers the cylinder theorem to the exact D0 machine in accepted [CI run 45174638945](https://github.com/FlareZ123/bb6/actions/runs/45174638945), preserving primitive-step counts. The remaining task is authentic reachability from A(9, []), not further verification of the already accepted tape transport.
