# Raw0 F344 E1 sibling frontier

**Status:** Four complete E1 children locally kernel-checked at weighted bound 7014, using exact source-accepted Raw133 dependency objects. Three further conditional cuts checked. Remaining source checks and the original Raw0 graft join are pending. This is not an unconditional Raw0 Cover or a global residual decrement.

The parent immediately before step-14 E1 query is `1RB0RC_0LA---_1LD---_1LE---_1RF---_1RA0RF`. Nine E1 siblings already have Agent50 side-cycle proofs. E1=0LB is the F344 path, with C1/B1 handled by Agent50. This work considers the other fourteen siblings only. All ordinary labels are introduced by this point (cut 6). Each E1 sibling has three holes, hence 25^3 literal completions.

## Exact checked progress

The generated theorem `BB6.Agent34F344E1.<module>.closed` states that **every compatible total completion** has WeightedBound 7014. Local Lean 4.36.0-rc2 accepted:

| E1 | Module | Side leaves | Last-hole leaves | Internal splits |
|---|---|---:|---:|---:|
| 0RA | E1AR0 | 63 | 7 | 3 |
| 0RB | E1BR0 | 143 | 19 | 7 |
| 1RB | E1BR1 | 188 | 43 | 10 |
| 0RD | E1DR0 | 165 | 20 | 8 |

These four disjoint cylinders account for 62,500 literal completions; no residual remains in their cuts. Source/axiom audit: all four `closed` and `bounded` theorems use only propext, Classical.choice, Quot.sound. The checker independently evaluates every side-cycle, last-hole and first-hole weighted transition. The conditional `bounded` interfaces of E1AL1, E1AR1 and E1CL0 also compiled.

## Discovery and remaining work

The first-hole tree of all 14 siblings has 160 splits and 3694 leaves: 2727 side-cycle candidates, 893 last-hole candidates, and 74 open. The deterministic scanner is untrusted; every claim requires the Lean checker. The existing Agent1 NGram search at width <=10 found 61 candidate proofs for the 74, leaving 13 misses (one reaches its last hole at step 1241 in a separate extended replay). These candidates are not yet inserted into the cut proofs.

## Reproduce

Run `python generate.py generated`. Use exact Raw133 artifact [15297282276](https://github.com/FlareZ123/bb6/actions/runs/46228796517/artifacts/15297282276) (ZIP SHA256 0fabc57b4c75b5e2cdf49c37b6c6a4c2e3a8adeb373e0786d69565e98e909819). Set LEAN_PATH to generated and unpacked tmp/a46-raw13; compile E1Base first. For the four accepted modules, the exact generated UTF-8 source SHA256 values are:

- E1Base: 796578c410b956b72f547115514dcae13cc31b169dee7ce67b5a6cf72bc01974
- E1AR0: 1b6bc79fe1319bad8974e5156ef6394f00e42a8ae6dfeaa3b3e77816bf42e89f
- E1BR0: bfb6095c03c52ed0addb2edc0fc4d4f78579fd763a62c73757b43fb392ab3dee
- E1BR1: 11f7e8cc108cc61abd9161ff9741dc72555bf35bf2209b31fe4efedf50635283
- E1DR0: 4d8d0cfefc53ae32e7397e566f44af2c720f2df558f890ea2685be6dcb48638d

Source checks used the supplied RC2 toolchain, original Raw133 artifact source/object closure and no native_decide. No new workflow. The next useful edge is closing the 12 remaining hard candidates, then composing the E1 split with Agent50's C1/B1 proof. Do not duplicate Agent50's pending F344 compressed join.
