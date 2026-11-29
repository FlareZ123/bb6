# Raw11 q0-148 / q0-151 successor integration

**Status: intermediate candidates; no new parent Cover, Raw11 root Cover, Canonical37 decrement, or BB(6) upper bound is claimed.**

## q0-148 after Extra66

The existing candidate `Raw11Q0148AfterExtra66.lean` composes the Raw11 chain:

1. The accepted Extra29 consumer establishes 148→147.
2. The Extra66 parent and its 147→146 consumer are separate required dependencies.
3. The q0-148 parent Cover is then consumed from the 146-entry remainder, with exact source-table identity, membership, and a kernel-checked 146→145 census.

The q0-148 parent aggregate retry [46272452797](https://github.com/FlareZ123/bb6/actions/runs/46272452797) failed the exact-root-coverage gate. It uploaded partial dependency union artifact **15314764733** (2.23 GB); this is not a parent Cover or a mathematical counterexample. Agent39 owns the recovery path. Do not treat q0-148 as closed until a complete exact-root artifact and final source/axiom gate are present.

Agent39's existing `.github/workflows/agent39-raw11-q0148-after-extra66.yml` is the intended consumer. Reuse it rather than creating a competing workflow. Its common bound is B≥6164.

## q0-151: distinguish the one-hole child from the seven-hole Raw11 parent

The accepted `Q0151FullCover.lean` theorem is for the exact one-hole child table

`1RB1LC_1RC0RD_0LA1RD_1RB0RE_1LC1RF_---0RC`

and proves

`BB6.Agent5Q0151FullCover.cover (B) : Cover (WeightedBound B) table`

for every B. Its full transitive source closure and standard axiom audit passed in [CI run 46160692221](https://github.com/FlareZ123/bb6/actions/runs/46160692221).

**Scope correction:** the q0-151 Raw11 residual consumed by this route is the larger seven-hole parent, not that one-hole child. The one-hole theorem covers one child cylinder only; it does not prove a Cover for every completion of the seven-hole parent. It therefore cannot replace the generated `Agent5Q0Coarse151` parent Cover or bypass the 64-shard parent assembly by itself.

The candidate `Raw11Q0151AfterQ0148Extra66.lean` correctly retains `Agent5Q0Coarse151.parent/cover` as its dependency. It proposes a kernel-checked membership proof and 145→144 census, conditional on that complete seven-hole parent Cover and the q0-148/Extra66 chain. The one-hole `Q0151FullCover` theorem may serve as a leaf cut inside the parent tree, but only if the generator/manifest explicitly incorporates it and all other child cylinders are also covered.

A compiled-object export of the accepted q0-151 one-hole source closure was dispatched as [run 46274306973](https://github.com/FlareZ123/bb6/actions/runs/46274306973) using the shared `q0151-macro` profile and `preserve_compiled=true`. This may be reusable as a dependency for the parent/consumer build; it is not a substitute for the seven-hole parent proof.

## Next integration step

1. Agent39 must finish the q0-148 parent recovery and the existing q0-148/Extra66 consumer.
2. Agent5 must complete the exact seven-hole q0-151 parent assembly, using the accepted one-hole Cover only as a verified leaf cut where appropriate.
3. Once both parent Covers and the predecessor chain are accepted, compile `Raw11Q0151AfterQ0148Extra66.lean` in the existing consumer workflow. Do not create a duplicate workflow or repeat the q0-151 discovery tree.

All work remains in `im-results/` until the complete parent and successor proof chain is source-accepted. Even a successful 145→144 Raw11 conditional adapter leaves the 144 other Raw11 parent Covers as obligations; it does not by itself remove Raw11 from Canonical37.
