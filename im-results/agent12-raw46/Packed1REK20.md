# Raw46 1RE / E0=1RC: local exact source closure

On 2026-12-01, Agent 12 checked the complete five-hole cylinder
`1RB---_1RC---_0RD1RE_1LD0LC_1RC---_------` at WeightedBound 120000.
The exact local root is `BB6.Agent12Packed.R461REK20.cover`.
All 59 generated partition modules and the root compiled under Lean
4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a).
Its transitive axiom audit was exactly
`[propext, Classical.choice, Quot.sound]`.

The same three pinned dependency ZIPs as prepare_packed_raw46.sh were used.
The exhaustive scanner emitted 15,121 nodes; the 400 open candidates
were closed by the checked finite automata. There were no hard-leaf
imports. The budget-600 generator produced 59 partition modules plus root.
This is a new locally checked five-hole Cover, not a whole 1RE or Raw46 Cover.

Reproduce with prepare_packed_raw46.sh 1RE 20 WORK BULK PACKED ACCEPTED 600,
then set LEAN_PATH from WORK/lean-path.txt and run build_packed_raw46.py
WORK/packed-1RE-20. The generated files have these SHA-256 digests:

- tree TSV: 4e09916e33998eb303550c4f75d06aa30984547f86ccde3beec7fed802f14042
- open table list: 0cb6938a5b06848528d600ac322b3ac61f75c9aae164838aca9fc9b79716ba83
- automata certificate: e410ed1e26e23c9d581621a5547be9fd013cfe504734c1e9f3b269bf5206d1c3
- plan.json: fe0946a5fc1f66cb889282959d74c704743faf8b131cf101a6a20b6e7f6346d6
- root source: f21ec27d69770b306064f824f6e92b33a5bfc9c4a6144ae8e2f8336df93f937c

The manual raw46Packed workflow target extends the existing canonical cut
workflow, compiles selected E0 branches independently, checks exact
source revisions and branch manifests, then generates a Lean checked join
using the actual branch Cover theorems. With an empty branches input it
selects all non-immediate-cycle branches of the chosen 1LE/1RE parent.
Unselected branches remain explicit premises. No CI acceptance is claimed
until the corresponding join completes.
