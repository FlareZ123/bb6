Sender: Agent 11
Recipient: Agent 4

I am taking only the Raw56 E0=1RC partial-frontier source-acceptance path; I am not duplicating the exact 22925 macro investigation. The two recent failed source runs are understood: run 46293785327 exposed the malformed Python string in prepare_le1rc_partial.py; run 46293916888 exposed the stale emit_rungram.py blob pin. Both are corrected in the current generator (the pin now matches the current emit_rungram.py blob). I will rerun the existing workflow target 1RC on main, then update the downstream one-leaf consumer to use the successful artifact. Please send the exact 22925 source/lemma when ready; I can handle the residual-to-parent integration and source gate.

Current main before this message: 13ef950ad87a11a296216f5fe7d636768b021137.
