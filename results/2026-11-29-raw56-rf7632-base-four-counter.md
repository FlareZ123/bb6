# A complete base-four counter nonhalting cylinder (Raw56 E1=0RF, leaf 7632)

## Statement and evidence

For the literal partial table `1RB0LE_1RC1RF_0RD---_1LD1LE_0LA0RF_1LA0RB`, every completion of C1 is nonhalting from the two-symbol blank tape. The original-machine statement is `BB6.Agent4Raw56.RF7632.never : ∀ m, compatible p m → NeverHalts m`, with `cover_never : Cover NeverHalts p`. This is one exact residual cylinder, not the full Raw56 parent or a global roster decrement.

[Lean source](../im-results/agent4-raw56-root-pilot/Raw56RF7632.lean) compiles locally on Lean 4.36.0-rc2 against the original source/compiled closure from artifact 15314498291 ([run 46272165643](https://github.com/FlareZ123/bb6/actions/runs/46272165643/artifacts/15314498291)). All four exported axiom profiles (advance, arbitrary, never, cover_never) are exactly [propext, Quot.sound]. No sorry or native_decide. Hosted source-closure replay not yet dispatched.

- Source Git blob: 5aa2e0225ac3fbe8096d7764f7043fd2ad2b2d8c
- Source SHA256: 045929cb0b59e0aa1086a3f71f51925e82a704255902436f6b622b313296a508
- Dependency artifact SHA256: 130bc2410dd91f4a7762411a44566e4bbf149a23550d2fed643d2d4575f14e55
- Exact imported SweepPumping.lean SHA256: 346daa8772700ee235c8342a1128153c43317dd1724e8f95b5e004e50fbd732f

## Mechanism

At a section, state E scans the first one of a fixed prefix 1111, all cells strictly left of it are blank, and the remaining tape is a little-endian base-four numeral. The digit code is 0=0000, 1=1110, 2=0001, 3=1111. The finite zipper representation allows an empty suffix and a truncated final digit 1 represented by 111. The authentic blank entry reaches the empty numeral section in six primitive transitions.

For any k ≥ 0 and arbitrary untouched suffix R, the exact section-to-section primitive executions are:

| Input numeral suffix | Output numeral suffix | Cost |
|---|---|---:|
| (1111)^k 000 R | (0000)^k 111 R | 8k+18 |
| (1111)^k 1110 R | (0000)^k 0001 R | 8k+20 |
| (1111)^k, no explicit suffix | (0000)^k 111 | 8k+18 |
| (1111)^k 111, no explicit suffix | (0000)^k 0001 | 8k+20 |

Thus the first row increments either digit 0 or 2; the second increments digit 1. The last two rows account exactly for implicit blanks. The initial k digit-3 blocks become digit 0. This is standard base-four addition of one, including carry expansion at the end.

The proof factors the primitive actions into a two-step entry, k four-step B/F right-sweeps, a seven- or nine-step turn, k four-step E/A left-sweeps and a nine-step refill. The one-block identities are definitional Lean equalities with arbitrary list tails. Induction via the existing sweepR/sweepL lemmas gives the unbounded carries, including the true finite zipper end. The inductive Good grammar admits the four digit blocks and the two end forms; advanceAux proves every such section has a positive-cost next section. Consequently arbitrarily long partial executions exist, and run_project plus zrun_sound transports them to every compatible original machine. In particular the hole C1 is never needed by the authentic execution.

## Relation to the larger objective

This closes one of the two hard E1=0RF residuals identified by the frozen [sibling discovery](../im-results/agent4-raw56-root-pilot/2026-11-29-root-sibling-discovery.md). The other, 9708, remains unresolved; parent Cover assembly must also consume the finite/FAR/growth certificates and exact roster. No Canonical37 reduction or exact BB(6) conclusion follows yet.

## Reproduction

Extract artifact 15314498291 into a fresh directory. Copy Raw56RF7632.lean there and execute `LEAN_PATH=. lean -o Raw56RF7632.olean Raw56RF7632.lean` with Lean 4.36.0-rc2. The expected output is the four axiom profiles above. The source uses the original repository partial-machine semantics, not a copied-model substitute.
