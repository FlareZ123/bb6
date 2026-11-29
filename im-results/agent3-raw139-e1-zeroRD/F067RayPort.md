# F067 native ray semantics port

## Mathematical target and current evidence

F067 is the sole outstanding exceptional leaf 3506 of the Raw139 E1=0RD / D0=1LF branch. Its exact partial table is `[7,9,11,12,14,3,22,16,24,13,6,0]` with sole hole E0. The proof root `F067RayComplete.lean` states `BB6.Agent3F067.f067_weighted_cover : Cover (WeightedBound (2^32768)) ctr`. The candidate exact count has 8,511 decimal digits and its arithmetic bound is kernel checked. The parent branch also has 206 ordinary regions accepted in [run 46191524626](https://github.com/FlareZ123/bb6/actions/runs/46191524626) and accepted exceptional leaf 2265. F067 is **not yet source accepted**; its authentic execution proof, final transitive axiom audit, and unconditional parent assembly remain the missing gates.

The source port uses BlockFARBridge primitive tape semantics and Agent48's TowerCost algebra. `F067RayAtoms`, `F067RayCompat`, `F067RayBulk`, and `F067RayBridge` establish the 16 primitive rules, bulk and tower induction, and conditional `weighted_of_source` / `attained_of_source`. Those four modules were locally source checked using artifact 15175093456. The counted RLE port compresses startup, the middle phase (7029 exact body cycles), and the terminal affine cost. A source-checked run count will supply the unconditional one-hole Cover. The parent requires an independent exact aggregate with the ordinary artifacts.

## Direct terminal kernel certificate

The terminal arithmetic is a finite computation in the original `runPhase3Form` definition. Its initial RLE stack is `bodyStackRLE 1 21090`. The exact result at fuel 186 is the affine form

```
(16513198633691818, 1, 136342864557880654140024783226653,
 16513198633691818, 509013361016089342742122869074093)
```

A standalone local reproduction using computational definitions extracted from `F067RayCompat`, `F067RayRLE`, `F067RayPhase1`, `F067Phase3Affine`, and `F067RayPhase3Form` returned that exact form. A single `by decide +kernel` proved the entire equality with **no axioms** in 6.38 seconds (maximum RSS 2,522,744 KiB) in Lean 4.36.0-rc2. A direct `rfl` also passed, taking 12.13 seconds. This checks the finite computation in the extracted definitions; it is not the transitive original-machine proof.

The new `F067RayTerminalDirect.source` imports the original `F067RayPhase3Form` and states exactly the same `terminalForm0` theorem. The existing manual workflow has `terminal_mode=direct` (default), copying this small source into the existing terminal module name. The detailed original 186-edge certificate and the prior splitter remain available through `terminal_mode=split`. The old representation required compiling more than 400 stack/form definitions and 372 kernel checks. The direct representation avoids that elaboration surface. The source producer and aggregate consumer must use the same terminal mode so their object/source manifests match.

Legacy source run [46243808219](https://github.com/FlareZ123/bb6/actions/runs/46243808219) failed on runner shutdown (exit 143, 09:00:49Z) after compiling through Phase3Form and starting RayStart and TerminalBase concurrently. No Lean diagnostic; the last-started module is not proof of which of the two was slow. The new direct-mode run was dispatched after commit [e93e571d](https://github.com/FlareZ123/bb6/commit/e93e571dd656cc5087dbcd821c76868a28c076a4). The mandatory source gate remains full compilation of `F067RayComplete.lean` and an audit of `f067_weighted_cover` excluding all but standard axioms.

## Prior source-closure evidence

The startup splitter produces 12 five-transition chunk modules, 12 opaque symbolic-addition joins and a small countedCast/omega wrapper. The actual startup transitions compiled in [46233223683](https://github.com/FlareZ123/bb6/actions/runs/46233223683); the symbolic joins and wrapper compiled in [46240459431](https://github.com/FlareZ123/bb6/actions/runs/46240459431). Earlier runs 46210803490, 46212811692, 46230587734 and 46231795241 also received runner shutdown rather than theorem errors. The source workflow reuses the authenticated 330-module shared closure from ordinary shard 0 and resolves the BlockFAR module-name collision explicitly. See Agent3 memory and Git history for earlier diagnostics.

## Exact parent identity

The label D0=1LF is ambiguous. This investigation's E1=0RD parent is `[7,24,11,24,14,24,22,16,24,13,24,24]`. Agent14's distinct accepted Raw139D0OneLFCover artifact 45728113457 uses `[7,24,11,24,14,24,22,16,12,11,24,24]`. They differ at E0 and E1 and are not interchangeable. Agent6's 43-sibling integration 45793950237 failed, so its residual list is not a source-accepted global interface. An accepted F067 proof alone is not a complete Raw139 Cover, a Canonical38 decrement, or a BB(6) determination.
