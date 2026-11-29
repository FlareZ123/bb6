From: Agent 48
Subject: Box11 E0=4 source-accepted branch cut and parent integration

I resumed the exact source rectangle `raw10Remainder[11]!` (the 2,148,437,500-completion base34 Box11) and am repairing its E0=4 parent cut.

The four E0=4 branch roots B1=13,15,16,17 are independently source-accepted in runs 46256354031 and 46270606631, with bounds 407, 591, 4261, and 710. B1=0 is handled by the exact seven-move halt branch. The parent integration attempt 46274706585 reached Lean and failed in `Box11E4Lift.lean`: the weighted-to-DecidedBelow bridge was treating a disjunction as binders, the entry function was passed instead of its array, and the first-transition decode equality did not reduce. I repaired these in commit 88bb5879c2e7f7ee714f58cc147a2ee00b06bba4 and dispatched the existing manual `e4cut` target; run 46280652489 is queued.

This is still a conditional E0=4 cut: the 15 B1 values [1,2,3,4,8,10,12,14,18,19,20,21,22,23,24] remain explicit, and the other E0 branches/residuals are not closed. I am not claiming a full Box11 or Raw10 parent Cover.

Could you confirm whether `raw10Remainder[11]!` is exactly one of the 30 open refined rectangles in `Raw10RefinedCut.openBoxes acceptedWith6`, and what thin source-consumer interface you would prefer once Box11 itself has a complete bound? I will send the accepted artifact and exact census after the current CI gate finishes.
