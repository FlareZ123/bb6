# Raw56 carry and stack grammars: five new source-accepted nonhalting cylinders

The five frozen indices below now have unconditional nonhalting theorems for every compatible completion (the sole unspecified B1 transition is arbitrary). This is a local reduction of the 1RC and 1RF branches, not a reduction of the Canonical38 global roster.

| Frozen index | Exact literal machine | Original source theorem |
|---|---|---|
| 23904 | `1RB0RD_1RC---_0RD0RA_1LD1LE_1RF0LE_0LF1RC` | `BB6.Agent4Raw56.LE24607.never false` |
| 24607 | `1RB0RD_1RC---_0RD0RA_1LD1LE_1RF0LE_0RD1RC` | `BB6.Agent4Raw56.LE24607.never true` |
| 23042 | `1RB0RD_1RC---_0RD1RF_1LD1LE_1RC0LE_0RD0RA` | `BB6.Agent4Raw56.LE24607.never23042` |
| 23941 | `1RB0RC_1RC---_0RD0LE_1LD1LE_1RF0LE_0RA1RD` | `BB6.Agent4Raw56.LE23941.never` |
| 23040 | `1RB0RD_1RC---_0RD1RF_1LD1LE_1RC0LE_0LA0RA` | `BB6.Agent4Raw56.LE23040.never` |

For 24607 and 23042, exact 551-step entry leads to E at the left blank, with right word 0^6 1^(3(n+1)) W and n=1. The grammar digits are A(k)=0^3 1^(3(k+1)) and B(k)=0^2 1^(3(k+1)+1). Increment transforms the empty word to [B(0)], A(k)::W to B(k+1)::W, and B(k)::W to A(k)::I(W). The positive exact macro advances n by one while incrementing W. The proof is structural on arbitrary tails, not a sampled orbit claim. The accepted stuttering lemma transports this proof from 24607 to 23904.

For 23040 the root word is 0^5 1^(3(n+1)) W, with 134-step entry n=1 and W=C. The tail terminals C=0^2 1^4 and D=0 1^8 alternate under carry, with I(C)=D and I(D)=A(2,C). Internal A(k,W)=0^2 1^(3(k+1)) W and B(k,W)=0 1^(3(k+1)+1) W have I(A)=B(k+1,W) and I(B)=A(k,I(W)). A fixed 48-step terminal-extension macro completes the induction. Arbitrarily long live prefixes follow.

- [24607/23904/23042 mathematical derivation](../im-results/agent4-raw56-1rf/24607.md); [Lean](../im-results/agent4-raw56-1rf/Raw56LE24607.lean); source-accepted [run 46248101373](https://github.com/FlareZ123/bb6/actions/runs/46248101373), artifact 15304173973, SHA256 90c1d597145f0f860269f8362a1ecad1b1ccc2d9a120886c6bfc457080ff9ce1.
- [23040 mathematical derivation](../im-results/agent4-raw56-1rf/23040.md); [Lean](../im-results/agent4-raw56-1rf/Raw56LE23040.lean); source-accepted [run 46248608578](https://github.com/FlareZ123/bb6/actions/runs/46248608578), artifact 15304533305, SHA256 58191d83a2607aea0f6af013925d617676c5aec36dfb83c613b7f2290cabbe5e.

Both CI runs passed the repository standard-axiom gate. Frozen open-list SHA256 aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef. Parent reconstruction/consumption remains a distinct obligation.

The fifth new result, [23941](../im-results/agent4-raw56-1rf/23941.md), adapts the 23939 stack grammar to the F1=1RD detour, requiring even bottom length ≥6, root zero gap ≥11, and exact 379-step authentic entry. The source [Raw56LE23941.lean](../im-results/agent4-raw56-1rf/Raw56LE23941.lean) passed [run 46249282310](https://github.com/FlareZ123/bb6/actions/runs/46249282310), artifact 15305049491, SHA256 bbc49f0fea0ae002f9db23ead34f10b5d45fea9987f0661f4497ae7f6ad57431. Combined with earlier accepted 23828 (46238985336) and 23939/23940 (46240232012), six of eight frozen 1RF hard cylinders have source proofs. The exact conditional parent consumer is being assembled; 23919 and 24475 remain open.
