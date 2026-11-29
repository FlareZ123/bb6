# Two Raw56 residuals: a common bilateral modular-stack nonhalting theorem

## Claim and original-source evidence

The two exact one-hole partial machines

- RF9708: `1RB---_1RC0LD_0RD0RC_1LD1LE_1LF0RF_0LA1LA`
- RA7103: `1RB1LA_1RC0LD_0RD0RC_1LD1LE_1LF0RA_0LA---`

are nonhalting on blank for **every compatible physical completion** (25 per cylinder, 50 disjoint physical tables in total). The missing A1 and F1 instructions, respectively, are never needed. These are two actual named residuals of the frozen Raw56 E1=0RF/0RA cuts; neither is a literal in the supplied expanded 1094 community roster. Their decisions do not establish an independent community-roster decrement.

[Raw56BilateralStack.lean](../im-results/agent4-raw56-root-pilot/Raw56BilateralStack.lean) is a single parameterized original-source proof, checked locally in Lean **4.36.0-rc2** against the retained source/dependency artifact **15314498291** (accepted Raw56 1RF proof bank). Exported theorems `BB6.Agent4Raw56.BilateralStack.rf9708`, `.ra7103`, `.advance`, `.arbitrary`, `.never`, and `.cover_never` all print exactly `[propext, Quot.sound]`. No admitted goals or native computation oracle. Exact generalized source Git blob `92aa60ad56a8bc2d864f5134815162323a4a1d7b`, SHA256 `88f5b559232ac51923a535b5a55313cd346b260ff0c00326fb5c1508ea3a3c83`. The earlier standalone RF proof (Git blob `15ae82ac50d30d3ebf74486feb1933f3d6eb8ddb`) is preserved in [Raw56RF9708.lean](../im-results/agent4-raw56-root-pilot/Raw56RF9708.lean).

## Bilateral invariant

Use the source zipper convention: L contains the head bit followed by cells to the left, nearest first; R starts immediately to its right. At an E section the left language is
```
G = (000 | 11)* (epsilon | 0 | 00)
L0 = {epsilon, 0, 00} union 000 G.
Rgood = (1^(3i+1) 0^(2j+1))* 1^a, i,j >= 0, a >= 1
```
The grammar allows independent i,j at each pair. The initial E0 section at step 11 is L=epsilon, R=1011. Each return below preserves L0 and Rgood, without constraining an untouched suffix beyond its grammatical type.

1. Four steps from E0 consume its three leading zeros (including implicit blank zeros at the left end), leaving C with left stack 111V for V in G. If the active right one run has length a, C clears a cells in a moves, retaining a scanned one.
2. If the following gap is exactly one, D turns immediately and after another three steps the section is E with L=0^(a+2)11V and the subsequent right one run intact. The total cost is a+7. Because a=3i+1, a+2 is a positive multiple of three. Thus L0 holds.
3. If the following finite gap is at least three, or the right word ends, C and D execute the return in 2a+6 further steps, restoring E on a one, with left stack 1V and right stack 1^(a+4)T. For a finite gap T is the original tail after removing its first two zeros; for a blank end it is empty. The remainder right word after its first one is 1^(a+3)T and belongs to Rgood: odd gaps remain odd, and a+3 preserves residue one modulo three. The blank-end case uses the unrestricted final positive run.
4. With E on a one and the next right symbol one, a five-step microcycle moves one cell left and deposits a zero immediately after a retained right one. In RF, the second step is F1; in RA it is A1; both perform the same write and move to A. Induct over V: every leading 11 pair consumes ten steps and deposits two zeros. The next 000, short zero suffix or blank end returns to E0 in five steps and deposits a final zero. Hence the inserted right prefix is 1 0^(2k+1) for k pairs, and the resulting left word belongs to L0. The cost of this part is 10k+5.

All finite identities hold with arbitrary untouched suffixes; `sweepR`, `sweepL` and `join0` supply the unbounded sweep compositions. `advance` proves existence of a positive-cost next grammatical section for both variants. `arbitrary` iterates this lemma from the exact 11-step blank entry to obtain a live run at a time at least any prescribed n. `never` uses `run_project`, `zrun_sound`, and original `run_append` to conclude `NeverHalts` of every compatible complete machine. The theorem is uniform over both unknown instructions.

## Remaining proof obligation

RF7632 was independently closed by the [base-four theorem](2026-11-29-raw56-rf7632-base-four-counter.md). Thus the frozen E1=0RF discovery's two hard residuals now have locally kernel-checked nonhalting proofs; the E1=0RA hard set has three open residuals (3522, 5388, 5542). The full six-hole RF parent still needs the exact finite/FAR/late certificate bank, all eleven symbolic growth proofs where applicable, and an exhaustive source-accepted cut composition. No parent Cover, canonical roster decrement, or universal upper bound is claimed here. These new leaf Covers are suitable inputs to the actual checked residual bank.

Reproduction: extract artifact 15314498291 into a fresh directory, copy the exact generalized source above there, run `LEAN_PATH=. lean -o Raw56BilateralStack.olean Raw56BilateralStack.lean` under Lean 4.36.0-rc2, and inspect the six printed axiom profiles. Local compile succeeded; hosted reproduction and parent integration remain separate.
