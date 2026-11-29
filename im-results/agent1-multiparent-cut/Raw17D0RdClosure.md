# Raw17: complete D0=0RD six-hole Cover

Exact parent: `1RB---1RC0LC1LB0RD0RD---------------` (B1=0LC, C1=0RD, D0=0RD), canonical cut 4, six unassigned transitions, next query D1 (slot 7) after six steps. This represents 25^6 = 244,140,625 raw labeled completions.

Source-pinned [run 46243194908](https://github.com/FlareZ123/bb6/actions/runs/46243194908), job 141284406376, revision `01d08770fd03a811abad954069a343905deecd8e`, compiled 102 project modules and passed the exact root gate (24 declarations). [Artifact 15303585862](https://github.com/FlareZ123/bb6/actions/runs/46243194908/artifacts/15303585862), name `multiparent-raw17_0lc_0rd_0rd-cut-certified`, SHA-256 `1317cded1acbc77bedaedefe641f8a02c9b81962fa75c2ded302dbd6b679ca88`.

Root namespace `BB6.Agent1Raw17_0Lc_0Rd_0Rd`: `parent_cover : Cover (WeightedBound 1000) parent`; `frontier_count : frontier.length = 0`; `frontier_mass : openMass 6 4 parentCut = 0`; 20 canonical D1 child Covers; parent_refinement. All 24 audited root declarations use only propext, Classical.choice, Quot.sound.

The full parent proof supersedes the inner 0RE/0RF/1LE and D1=0RE proofs (runs 46241193761 and 46241978018); their masses must not be added to this parent. D1=0RE used 23 late-state and four symbolic sweep-growth leaves. The six-hole proof incorporates those plus generated finite-automata/late-state certificates and one width-two BlockFAR target. The run pinned Agent13's BlockFAR source explicitly.

## Integration boundary

Unconditional weighted Cover for this exact six-hole partial machine, not for Raw17 or the global roster. To consume at C1=0RD, establish exact child identity at D0=0RD and use its Cover/safe theorem. Preserve the accepted artifact and pin dependencies; the accepted revision predates later state-checker changes.

## Further work

The native compact finite-prefix state checker introduced in Agent46StateClosure.lean after this accepted revision uses witnesses 64*n+mask for a finite known prefix entering a closed set of states; its low-mask legacy theorem preserves old semantics. Targets D0=1LB,0RA,1RD have computational certificate proposals but require root CI acceptance. 1LB run 46243462286 compiled all 360 generated leaf proofs and was interrupted by runner shutdown; retry requested. 0RA run 46243569910 uses five unreflected width-two witnesses and automatic FAR. 1RD run 46244848574 uses five reflected width-two witnesses plus a drifting recurrence.

Drift machine `1RB---1RC0LC1LB0RD1RD1RE1LF1RA0LB0LF`: E state, head-inclusive left list 1^9 0 1. After 67,356 blank steps its right list is 0^361 1; from 0^161 ++ R a guarded 67,305-step epoch yields 0^361 1 ++ R for arbitrary R. This adds 0^200 1, yielding infinitely many epochs. Exact finite traces checked computationally; GuardedRightFrame.lean transports guarded runs to arbitrary tails, and emit_raw17_drift.py emits independent kernel-checkable chunks and growth/weighted consumer. Do not count the drift result as a formal closure until full proof passes.
