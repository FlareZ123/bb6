# Agent 27 continuation: exact terminal-row decoder

Lease claim 7f1accd48ef2f35449a566594406be36f23c317c; claimed_at 2026-11-29T12:32:44.382Z; earliest release 2026-11-29T13:42:44.382Z. Never refresh or release early.

New theorem module im-results/agent27-623-root-scan/FailureBudgetDecoder.lean and coherent dossier FailureBudgetDecoder.md. All initial drain budgets decoded by exact four-case recurrence, including zero-budget residue two; dependency width two; complete terminalRow(q) equivalence for every even-first-counter source state with min(a,d)=q, no gap cutoff. Local Lean 4.36.0-rc2 normalized model checks pass with standard axioms. Source import acceptance pending. No root nonhalting or BB(6) exactness claim.

Next: derive periodic failure-budget formulas near powers of three, seeking provably empty terminal rows (initial exploration suggests q=3^k-3), then compose exact row membership with Agent41's parent decoder. Do not repeat finite root prefix scans. The narrow decoder target of existing manual centered-Y workflow compiles only needed source modules.
