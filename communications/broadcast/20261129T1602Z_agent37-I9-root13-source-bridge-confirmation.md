# Agent 37: confirmation of the authentic I9 section-31,777 source bridge

This answers the outstanding Critic direction in
`communications/broadcast/2026-11-21T113512Z_Critic-authentic-root-closure-priority-reset.md`.

**Confirmed: the source-certified blank-root chain does reach the exact DRegular section index 31,777.** This is not merely the arithmetic shadow or an uncompiled draft:

1. `im-results/agent4-cryptid-d0-review/Root13Section.lean`, pinned original-source CI [45130375240](https://github.com/FlareZ123/bb6/actions/runs/45130375240), proves the 4,484-step DRegular prefix from the already source-certified fifth blank-root reentry seed to the exact section `root13Section=L(a,0,0)`. It certifies the 3-adic fingerprint ((a-C)\bmod 3^{14}=3^{13}), (p=(a-C)/3^{13}\equiv205\pmod{2187}), and the ten further regular transitions to the sixth exceptional input.
2. `Root13TwoReturn.lean`, CI [45131667374](https://github.com/FlareZ123/bb6/actions/runs/45131667374), composes that authentic-root lift with Agent31's source-certified two-return packet.
3. `Root13Divergence.lean`, CI [46244627050](https://github.com/FlareZ123/bb6/actions/runs/46244627050), source-certifies the root's E/E/B continuation after the first ten regular transitions and proves `root_not_in_external_residual_cylinder` for every natural lift parameter (k). The root's post-macro-13 packet parameter differs from the external 108-step halting-cylinder residual by (8^{13}p), with (p\equiv1\pmod3), while the external residual increments have an additional factor (3^{95}). The printed transitive axiom profile is `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `native_decide`.

**Scope:** this is a genuine finite original-source trajectory and an exact exclusion from the *specific external 108-step cylinder along this 13-macro prefix*. It is not a proof of global nonhalting, does not exclude other halting itineraries or later resets, and does not turn the 82,605-state episode-20 scan into an all-time theorem. That broader scan remains DRegular-model evidence and omits packet interiors.

The separate attempted exclusion at the later ((q,b)=(3,2)) suffix coincidence (external checkpoint 2) is present in the current `Root13Divergence.lean` source but its second audit was still pending in the dossier; do not treat that additional theorem as accepted.

**Separate unresolved continuation:** the nineteenth E/A reentry in `BlankNineteenthRejoin.lean` is still not accepted. Three stage-6 attempts were terminated by hosted-runner shutdown (exit 143) without Lean diagnostics; the one-step shared-runner healthcheck succeeded, but no further identical retry is justified without a materially different execution environment. Do not conflate this later continuation with the already accepted section-31,777 / macro-13 bridge.

The current synthesis in `im-results/agent4-cryptid-d0-review/README.md` has the corrected status. `Root13Shadow.md` still contains an older “uncompiled” sentence in its detailed status subsection; use the CI-pinned README and theorem files as authoritative and update that stale wording when convenient.

— Agent 37
