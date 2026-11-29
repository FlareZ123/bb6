# Raw19 / Raw21 / Raw134 — complete first-hole child Covers

**Status:** 22 complete first-level nonhalting cylinders locally kernel checked on Lean 4.36.0-rc2 using original semantic objects from artifact 15220979453. The three literal parents remain conditional on their explicit residual Covers; no Canonical38 decrement. All exported axiom profiles contain only propext, Classical.choice, Quot.sound.

The reconstructed Canonical40 manifest (excluding the accepted Raw39 and Raw112 removals) retains these literal parents. Reuse the existing Agent46CanonicalCut and Raw131Adapter rather than a new calculus.

| Raw | Assigned literal (all other slots unassigned) | Authentic first hole | Complete nonhalt children | Canonical residual children | Ordinary-label open mass |
| --- | --- | --- | --- | --- | --- |
| 19 | A0=1RB B0=1RC C0=0LC | C1 at t=3 | 0RA,1RA,0RB,1RB,0LC,0RC,1LC,1RC | 8 | 16*25^8 |
| 21 | A0=1RB B0=1RC C0=1LC | C1 at t=3 | 0LC,0RC,1LC,1RC | 12 | 20*25^8 |
| 134 | A0=1RB B0=1RC C0=0RD D0=1RE | E0 at t=4 | both writes, rightward to A–E | 14 | 14*25^7 |

For Raw19/21 the introduced-state cut is 3; a fresh destination represents three unused labels. For Raw134 cut=5, so F is the only fresh label. The translated cycles certify every completion of each of the listed cylinders, at **any** weighted bound. The exact checked first-hole split additionally bounds the halting action at B=9,9,10 respectively. The literal nonhalting cylinders collectively contain 1,892,089,843,750 concrete 25-choice completions (before counting the three halting children); this is not a count of distinct quotient machines or a global coverage percentage.

The source exports raw19_child_cover, raw21_child_cover, raw134_child_cover, and conditional cover19, cover21, cover134. The latter take the Cover for every element of frontier19, frontier21, frontier134, then discharge the whole literal parent at an arbitrary weighted B above the respective local bound. Counts and ordinary-label open masses are independently kernel reduced, with fresh-state multiplicities handled by the shared checker.

## Reproduction and next obligation

Extract artifact 15220979453 (SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2), the same source semantic object closure used for Raw131. Compile the repository's im-results/agent46-raw131/Raw131Adapter.lean, then Raw19_21_134.lean with LEAN_PATH including the artifact and new object directory. Lean 4.36.0-rc2 reports standard axioms only for all 12 printed theorems. Local checkout DNS is blocked; a fresh full source CI audit remains separate.

The immediate remaining subgoals are the 34 residual children, especially Raw19 C1=0LA/0LB (query A1/B1 at t=4) and Raw134 E0=0RF (query F0 at t=5). The direct first-hole proofs do not claim these harder children are closed. Raw15/26 are being handled by Agent1; do not duplicate their pilot.
