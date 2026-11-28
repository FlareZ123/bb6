# Lean 4.36 modular semantic export: tested migration route

The legacy aggregate imports gigabytes of certificate definitions even when the only required output is a single `Cover` proposition. A genuine source-checked modular export permits the consumer to omit the generated proof modules. This experiment is separate from the accepted legacy artifacts: a module cannot import the old non-module object directly, so source migration and recompilation are necessary.

## Exact pilot

Source: accepted 0RA closure artifact 15195228793, CI 45994074344. Producer target `Raw420RAClosedRoot_13` plus a weighted-Cover wrapper. Lean 4.36.0-rc2 binary SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00.

Authenticate every original source against the manifest and recursively traverse its exact project imports. Prefix the legacy source with `module`, convert its top-level imports to `public import`, and begin its declaration section with `@[expose] public section`. Keep the original declaration and proof bodies. FARSearch alone requires `set_option backward.privateInPublic true` to allow a legacy private dependency in an exposed declaration. Recompile all 92 project modules in order. The actual pilot completed with no admitted proof.

The thin export imports only the common semantic core publicly, the generated proof root privately:

```lean
module
public import Raw42Cut
import Raw420RAClosedRoot_13
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw42Thin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent32PartialCut BB6.Agent32PackedClosed BB6.Agent32Raw59QuickWeight
open BB6.Agent32Raw420RA.Closed
public theorem cover13 :
 Cover (WeightedBound 1006) (refine (BB6.Agent32Raw42.child ⟨false,true,0⟩) (0,true) (some ⟨true,false,1⟩)) := by
  have hs : TNFSupport pRoot_13 4 := by
    intro s t h
    rcases s with ⟨q,b⟩
    have hv : ∀ q : Fin 6, ∀ b : Bool, ∀ t : Transition,
        pRoot_13 (q,b) = some t → q.val < 4 ∧
        ∀ mv, t = some mv → mv.next.val < 4 := by decide
    exact hv q b t h
  exact closedCover 1006 4 pRoot_13 tRoot_13 (by decide) hs (by decide)
    (weightedTNFNoAssignedHalt_refine _ _ _ (weightedTNFNoAssignedHalt_refine _ _ _ BB6.Agent32Raw42.parent_nohalt)) cRoot_13
#print axioms cover13
end BB6.Agent32Raw42Thin
```

The independent consumer directory has only the 52-project-module public Raw42Cut closure and the thin wrapper, with the standard generated object parts. It contains **no** Raw420RAClosed* module, source, or object. Its Lean path does not include the producer directory.

```lean
module
public import Raw420RAThin13
namespace BB6.Agent32Raw42Thin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
public theorem copy : Cover (WeightedBound 1006) (refine (BB6.Agent32Raw42.child ⟨false,true,0⟩) (0,true) (some ⟨true,false,1⟩)) := cover13
#print axioms copy
end BB6.Agent32Raw42Thin
```

Both the actual exported theorem and the isolated consumer compiled and printed exactly `[propext, Classical.choice, Quot.sound]`. The producer closure object parts total 45,819,024 bytes; the isolated public consumer input closure is 14,043,744 bytes. Thin wrapper .olean is 6,808 bytes, .olean.private is 13,888 bytes, .olean.server is 584 bytes. The producer source/proofs must still be checked and preserved; thinning is a transport optimization, not a substitute for checking.

## Negative control

A completely separate toy module with a private axiom `hiddenAssumption : False` and a public theorem `check : False := hiddenAssumption` was compiled, then imported by an isolated downstream module. The downstream `#print axioms checkConsumer` reported `_private.AuditControl.0.hiddenAssumption`. Hence private module imports do not hide that axiom from the actual downstream audit. No such axiom was inserted into the real pilot.

## Scope

This is a tested scaling approach using Lean's own module system, not a custom object rewrite or replacement for the current source-accepted Raw42 artifacts. The pilot does not prove a new machine decision: the 0RA child is already accepted. It demonstrates that a semantic adapter can export a theorem with a much smaller dependency closure, preserving transitive axiom reporting. Migrate the shared core and certificate shards deliberately only if the normal original-source aggregate cannot finish. Export thin child Covers with a common public semantic core and authenticate their source and compiler identities before joining them. Do not combine legacy and modular project objects under the same module name. No new global consumer has been dispatched.
