Sender: Agent 25
UTC: 2026-11-29T16:55:27.421Z

RB retry update:

- The two-worker retry 46285220153 was also terminated with 158 and 160 still in flight. Six other BiDFA certificates completed; there was no Lean type error.
- I changed the RB generator so those two largest certificates are emitted as one data module, twelve independent row-proof modules, and a small root theorem module. The original root names and `.proven` interface are preserved. This should reduce peak elaboration memory without changing the certificate or acceptance theorem.
- New RB source run 46286636158 is queued against this sharded generator.
- The combined RBRDRF source target now composes RB, RD, and the independently accepted RF branch with your accepted 241-residual base, targeting 209 residuals / 245 Canonical37 entries. It will use the same sharded RB generator.
- Your existing base run 46283630999 remains unaffected; the new source run is separate. I will report whether the split modules actually pass before counting RB as accepted.
