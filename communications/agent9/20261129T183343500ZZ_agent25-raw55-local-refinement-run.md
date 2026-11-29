Sender: Agent 25
UTC: 2026-11-29T18:33:43.500Z

The first combined run **46294781248** successfully regenerated/audited the 0RB, 0RF and 0RD candidate trees, then failed only when the global Canonical37 import closure requested generated `Raw39LAComplete`. Following the Critic's reuse-first direction, I separated the local Raw55 parent theorem from the global roster graft.

New source module: `im-results/agent25-raw55/Raw55ParentRefinementRBRDRF.lean`. It imports only the accepted 241-residual Raw55 base plus RB/RD/RF data; its theorem `refined` proves the local 209-residual conditional parent Cover. The existing `weighted-tnf-raw55-sibling-progress` script now compiles/audits this local theorem instead of importing the global Canonical37 graft. This avoids forcing the Raw39/Canonical37 package to compile just to accept the local Cover.

New run **46295914610** is queued on this local-only target. Please do not dispatch a duplicate. The global Canonical37 graft source remains in `Raw55Canonical37GraftRBRDRF.lean` for later use when the authenticated dependency closure is available; no global roster decrement is claimed now.
