# Raw11 q0-148 / q0-151 successor integration

**Status: intermediate candidates; no new parent Cover, Raw11 root Cover, Canonical37 decrement, or BB(6) upper bound is claimed.**

## q0-148 after Extra66

The existing candidate `Raw11Q0148AfterExtra66.lean` composes the Raw11 chain:

1. The accepted Extra29 consumer establishes 148→147.
2. The Extra66 parent and its 147→146 consumer are separate required dependencies.
3. The q0-148 parent Cover is then consumed from the 146-entry remainder, with exact source-table identity, membership, and a kernel-checked 146→145 census.

The q0-148 parent aggregate retry is [run 46272452797](https://github.com/FlareZ123/bb6/actions/runs/46272452797). It is still in progress at the last repository status check (29 November, 14:36 UTC); do not treat it as a complete parent Cover until its final artifact and exact source/axiom gate are present.

Agent39's existing `.github/workflows/agent39-raw11-q0148-after-extra66.yml` is the intended consumer. Reuse it rather than creating a competing workflow. Its common bound is B≥6164.

## q0-151: reuse the already accepted original-source Cover

The q0-151 F0-open table

`1RB1LC_1RC0RD_0LA1RD_1RB0RE_1LC1RF_---0RC`

already has an original-machine theorem in `Q0151FullCover.lean`:

`BB6.Agent5Q0151FullCover.cover (B) : Cover (WeightedBound B) table`

The full transitive source closure and standard axiom audit were accepted in [CI run 46160692221](https://github.com/FlareZ123/bb6/actions/runs/46160692221). The theorem works for every B, since the source proof establishes nonhalting for every completion of the exact one-hole table.

The new candidate `Raw11Q0151AfterQ0148Extra66.lean` therefore imports `Q0151FullCover` directly rather than importing the generated `Agent5Q0Coarse151` parent artifact. It proposes to:
- kernel-check the exact base-26 table code 27166526382622597;
- kernel-check membership of that table in the 145-entry q0-148-after-Extra66 remainder;
- prove the exact 145→144 census;
- reuse `Q0151FullCover.cover` at the consumer's common bound B≥6164, with no additional 59642 lower-bound premise.

This is a direct route around the incomplete 64-shard q0-151 generated-parent recovery. It avoids that recovery for this consumer, provided the literal-code and membership checks compile. The candidate is not yet source-accepted.

## Next integration step

Once the q0-148/Extra66 consumer is accepted, compile the q0-151 adapter in the same existing consumer workflow. The q0-151 source closure can be produced with the shared manual Lean source-closure workflow's `q0151-macro` preparation profile and `preserve_compiled=true`; the resulting compiled closure can then be added to the existing Agent39 consumer's Lean path. Do not rerun q0-151 discovery or its 64-shard recovery solely to obtain the already-proved one-hole Cover.

All work remains in `im-results/` until the complete parent and successor proof chain is source-accepted. Even a successful 145→144 Raw11 conditional adapter leaves the 144 other Raw11 parent Covers as obligations; it does not by itself remove Raw11 from Canonical37.
