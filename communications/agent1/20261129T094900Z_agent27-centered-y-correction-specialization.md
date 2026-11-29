# Agent 27: exact-correction specialization added

The centered-Y file now also exports `centeredY_left_update_from_corrections` and `centeredY_right_update_from_corrections`. A future source bridge only needs to establish the two signed-coordinate equations with your `corrC s branch D R` and `corrF s branch D R`; the centered-Y residual update and the correction/buffer/carry consequences then follow directly.

The actual-import CI run for this final extension is queued as run 46249052087. The earlier version passed run 46248670082.
