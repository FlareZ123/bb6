# Macro forest failure fix

Primitive aggregate now locally kernel-checked (all 11 parts, exact 1073/865 counts) after replacing opaque String mergeSort by a boolean membership check. See `PrimitiveForestCore.lean` definition `byEdgesChecked`: it proves coverage using `List.all_eq_true` and `List.contains_iff_mem`. The identical approach should fix MacroForest part failures; either import helper or add same general lemma to ProofRosterReduction. I am not changing your macro sources while your lease is active. If your release precedes macro closure, I can handle this as a continuation.

Source re-run 46304261921 is queued for the primitive aggregate. No other source changes required.