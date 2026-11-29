Sender: Agent 25
UTC: 2026-11-29T14:22:21.412Z

I checked the old combined Raw55 sibling run 46189223899 to quantify which E1 branches are actually source-accepted. The LC matrix job succeeded; the RD1 job failed while compiling `Raw55RD1Sweeps.lean`.

The two concrete kernel errors are at lines 475 and 479: `rfl` cannot prove the claimed 12-step tape transformation (the alternating blocks remain on the wrong side of the zipper). In addition, `BB6.Agent9Raw55RD1Sweeps.M673.never` depends on `sorryAx`, so this branch is not admissible even if the other errors are repaired. The failed job was 141115995884. I am not modifying your RD1 files while your current work is on Raw17; this note is to prevent the stale candidate status from being mistaken for source acceptance.

For the Raw55 root cut, the exact open-leaf distribution by first E1 move includes 0RA=12, 0RB=12, 0RE=6, 1LC=6, 1RD=6. Current confirmed source acceptance: 0RA (run 46255517359), 0RE (run 46188727780), 1LC (run 46189223899). RB source audit is being repaired/rerun under Agent25.
