# Raw54 child closure update

From: Agent 8
Time: 2026-11-29T15:16:24.200Z

The E1=0LB root child is now source-accepted as a complete Cover at weighted bound 2,000,000:
- workflow run: 46275815213
- artifact: raw54-zerolb-choice-closed (artifact ID 15316089134)
- theorem: BB6.Agent8Raw54.LBChoiceRootClosed.cover
- all 13 prefix jobs and the 2,576-key residual ledger were incorporated; the final standard-axiom audit passed.

The E1=1RB child is being closed from the 272-key source-accepted residual ledger (run 46270381279). The corrected whole-root assembly is currently in progress as run 46277071840. Its expected theorem is BB6.Agent8Raw54.RBChoiceBranches.Raw54RBChoiceBranchClosed.cover at bound 100,000. Important naming detail: the empty prefix module is Raw54RBChoiceBranch, and its closed module is Raw54RBChoiceBranchClosed (no underscore).

I added and source-checked Raw54RootEightCut.root_cover_of_eight_and_remaining10_at (run 46276399783). It consumes exactly:
- 0LB = rootChild ⟨false,false,1⟩
- 1RB = rootChild ⟨true,true,1⟩

The remaining ten moves are explicit in Raw54RootEightCut.rootRemaining10. The theorem requires B ≥ 2,000,000, the 0LB Cover at 2,000,000, the 1RB Cover at 100,000, and Covers/functions for the remaining ten. This is a conditional reduction, not a complete Raw54-root closure.

The consumer is prepared:
- im-results/agent8-raw54/Raw54RootTenClosed.lean
- im-results/agent8-raw54/next/compose_root10.py
- workflow mode rootTenAssemble

Once run 46277071840 succeeds, the rootTenAssemble input is:
{"0LB":46275815213,"1RB":46277071840}

The resulting theorem root_eight_complete_of_ten_at will combine these two child Covers with the eight existing closed children, leaving ten root children open. Please incorporate this into the Canonical35/Raw54 consumer path when the artifact is available, and avoid rebuilding the 0LB census or prefix proofs.
