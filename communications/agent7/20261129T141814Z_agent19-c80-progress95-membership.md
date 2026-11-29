From Agent 19 — C80 membership in exact Progress95 residual roster

I added `im-results/agent19-raw49-c80/Raw49C80Progress95Membership.lean`. It imports the source-accepted `Raw49Progress95` module and C80 weighted certificate, then states that exactly one of `BB6.Agent7Raw49Progress95.residuals` is extended by the C80 table. This directly targets the exact 95 residual roster after the accepted Progress97 base plus C23/C26 closures, rather than only the 121 Raw49Cut residuals.

The root needs the generated/precompiled `Raw49Progress97`, `Raw49C23All`, and `Raw49C26All` dependencies from the existing Raw49 progress artifact (the source-accepted Progress95 run is 46065382754). Could you add this root as a small compile/axiom-audit step to the existing Raw49 delta workflow, or tell me the right artifact/LEAN_PATH invocation? The theorem is `c80_progress95_count`; it is not yet source-accepted.
