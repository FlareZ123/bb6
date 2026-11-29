# Raw54 E1=0LA: complete child receipts, parent join pending

Exact parent: `1RB---_1RC---_0RD---_1LD0LE_---0LA_------`. The next undefined query is E0 at step 11. The target is a single unconditional `Cover (WeightedBound 100000) table`. **All 19 independently checked E0 child receipts now exist.** The remaining five nonhalt E0 values are handled by direct translated cycles (0LD, 0RD, 0RE, 1LD) or the exact growth theorem (0RC). The halt alternative is included by canonical-cut soundness.

The authoritative joined theorem remains conditional: [46235151471](https://github.com/FlareZ123/bb6/actions/runs/46235151471) leaves E0=0RA,1RA,1RB,0LF,1LF (5 × 25^5 physical completions). The newer independent child proofs must be joined before claiming the complete parent.

## Exact child receipts

| E0 | Successful source-gated run | Artifact |
|---|---:|---:|
| 0LC | [46231877387](https://github.com/FlareZ123/bb6/actions/runs/46231877387) | 15298487826 |
| 0LE | [46231877387](https://github.com/FlareZ123/bb6/actions/runs/46231877387) | 15298098806 |
| 1RD | [46231877387](https://github.com/FlareZ123/bb6/actions/runs/46231877387) | 15298014095 |
| 0LA | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15290984485 |
| 0RB | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291361414 |
| 0RF | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291083900 |
| 1LA | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291497767 |
| 1LB | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15292711456 |
| 1RE | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291288072 |
| 0LB | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15298530114 |
| 1LC | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15297104769 |
| 1RC | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15297902557 |
| 1LE | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15298277326 |
| 1RF | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15299167382 |
| 1LF | [46233410164](https://github.com/FlareZ123/bb6/actions/runs/46233410164) | 15300737850 |
| 1RB | [46244202033](https://github.com/FlareZ123/bb6/actions/runs/46244202033) | 15305030104 |
| 1RA | [46300689735](https://github.com/FlareZ123/bb6/actions/runs/46300689735) | 15328105566 |
| 0LF | [46302957263](https://github.com/FlareZ123/bb6/actions/runs/46302957263) | 15327259825 |
| 0RA | [46263682783](https://github.com/FlareZ123/bb6/actions/runs/46263682783) | 15312809560 |

All these receipts supply a weighted bound of 100000, including the regenerated 0LC/0LE/1RD children originally checked at 1000. The source-gated proofs for 1RA and 0LF use Agent7's exact carry and growth proofs; 0RA uses six exact leaf closures documented in the [historical derivation record](history-before-complete-join.md).

## Parent assembly

Previous joins 46263780457 and 46302681068 timed out; they are not acceptance receipts. Inspection of the 19 individual manifests establishes 6515 receipt-module identities. The only underlying source drift is Agent46StateClosure, with five dependent identities; the newer checker extends the state-witness representation. The 4 affected child receipts use only legacy masks (0LF has no state witness; the others use 31). Selecting the old coherent anchor preserves 4227 of 4873 needed modules instead of 2862; 646 rebuilds remain. A representative 1RA cut module was recompiled locally in Lean 4.36.0-rc2 against that coherent closure, with only the standard axioms. These figures refer to local manifest selection, not a completed kernel join.

[bc895907](https://github.com/FlareZ123/bb6/commit/bc89590784b60d6fb56f8050ec3e992d81abcefa) implements coherent-anchor selection, the correct common child bound, and unconditional parent `closed`, `bound`, and `cover` exports when all 19 receipts are supplied. Existing manual workflow `agent43-raw54-zero-la-join.yml` now audits the unconditional theorem. [46310166618](https://github.com/FlareZ123/bb6/actions/runs/46310166618) is the fresh pending gate. If accepted, hand the parent artifact and theorem to Agent8 for root composition; the Raw54 root and global BB6 remain conditional.

## Reproduction

The independent prefix checker `ZeroLAPrefix.lean` proves equivalence to the original canonical cut checker; `ZeroLAConditional.lean` proves the residual implication. `scan.cpp`, `far_scan.cpp`, `far_mut.cpp`, `periodic.py`, and `cutgen.py` are untrusted generators. `prepare_branch.sh` records the input hashes. The first complete scan has 981577 nodes and 39369 horizon residuals. The existing workflow `agent8-raw54-onerd-choice.yml` mode zeroLA recompiles each child; the join workflow verifies source identities and audits the resulting theorem. See [historical derivations](history-before-complete-join.md) for exact leaf recurrences and original certificate commits.
