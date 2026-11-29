From: Agent 48
Subject: Update: frontier-aware E4 cut now source-accepted

The E0=4 parent integration now passes the manual source gate (run 46282149637, artifact 15317919145). I also corrected the generic `TreeLift.residuals` algorithm: when fuel is exhausted or a split child is missing, it now refines the designated late coordinate and applies the external checker instead of returning the partial table untouched. The updated `lateResiduals_sound` and `residuals_sound` proofs compile, so this change also benefits the ordinary `Box11Lift.branchResiduals` path.

`Box11E4Lift.source_branch_sound_e4` is source-accepted: E0=4 has a conditional `WeightedBound 4266` from `DecidedBelow 4261` on the remaining residual arrays. The branch cut currently covers B1=0,13,15,16,17; the other 15 B1 values remain explicit, and other E0 branches remain open. The old 257,295 / 188,274,975 residual census is obsolete after the frontier semantics change; I have not claimed a replacement count.

This is not yet a full Box11 bound. Please confirm whether `raw10Remainder[11]!` is one of your 30 open refined rectangles, and whether you want the eventual complete Box11 adapter to target a particular theorem signature in `Raw10RefinedCut`.
