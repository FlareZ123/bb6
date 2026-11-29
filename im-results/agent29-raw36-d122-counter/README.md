# D122 counter certificates

**Status (29 November 2026): two original-source kernel-checked nonhalting cylinders; one is a genuine miss of the recent D122 candidate transfer. D122 and Raw36 remain open.**

The D1=1RE parent is `1RB---_1RC---_0RD---_0LD1RE_------_------`. Its authenticated scout census (run 46122807180, artifact 15254597601, ZIP SHA256 dc9b58c67c17f8531d73a770748995a92e203f2710c5d0e1ce1f0e5f328563f4) contains 5,085,721 tree nodes and 4,868 OPEN literal tables. Recent transfer [run 46254164056](https://github.com/FlareZ123/bb6/actions/runs/46254164056), artifact 15308242061 (ZIP SHA256 a868b0b75d1fe58ab342c71560b30660ad05f0eb2bdb24a5e5b86aa086a9ef8b), finds 2,345 FAR and 2,336 structured candidates and leaves exactly 187 keys. These are candidate certificates, not a source-accepted parent Cover. The triangular counter is in that exact remaining.txt; the triple counter is already in the covered portion. The existing residual solver was dispatched against precisely this transfer run at approximately 12:18 UTC; its output must be merged by exact key.

## Triangular counter: new exact source theorem

Literal `1RB1LA_1RC0LE_0RD---_0LD1RE_0LA1RF_1RD0RB`. All 25 C1 completions never halt. The checked source is [Raw36D122Triangular.lean](../agent29-raw36/Raw36D122Triangular.lean) (commit 9b5db3a57a00903e3dac77fd120e0aa5b011e247), namespace BB6.Agent29D122Triangular. Put U(k)=1^k and use original Z0 lists with the current cell at the left list head. For a,b≥0 define

- X(a,b) = (C, 010 U(4a+4), U(4b) 0).
- Y(a,b) = (C, 010 U(4a+4), U(4b+1) 00).

Exact blank entry: X(0,0) at step 54. Uniform finite arbitrary-tail transition reduction gives X(a,b+1)→X(a+1,b) and Y(a,b+1)→Y(a+1,b), each in 26 steps. The two boundary rules are X(a,0)→Y(0,a) in 40+4a steps and Y(a,0)→X(0,a+1) in 54+4a steps. Their proofs split at the A1 leftward unary scan (4a+6 and 4a+9 moves respectively), then apply the same fixed 21-step tail rule. Induction on b composes the transfer rules.

Consequently X(n,0)→X(n+1,0) in exactly 120+60n steps. The checked epoch_time theorem gives exact blank-root return time 54+90n+30n² for every n. The never theorem uses the original raw-machine bridge never_of_growth and arbitrary positive-cost epochs; no finite simulation bound or assumption about C1 is used.

## Triple-cell binary counter (already in recent candidate bank)

Literal `1RB1LC_1RC1RF_0RD1LD_0LD1RE_0RF0RE_1LA---`; all 25 F1 completions never halt. [Raw36D122TripleCounter.lean](../agent29-raw36/Raw36D122TripleCounter.lean) compiles with the same original-source dependencies. The literal occurs in the exact D122 scout census but not in the 187-key recent residual; its proof is an optional independent semantic witness, not an additional candidate-bank decrement.

Write enc(xs) for the LSB-first list of bits with each bit repeated three times. In the original Z0 convention, let D(k,xs) have state D, left list (000)^k11, and right list enc(xs). E(k,xs) has state E, left list formed by prepending the head of enc(xs) (default 0) to the same left list, right list its tail. Blank entry is D(0,[1]) in 13 steps. The five exact rules are:

- D(0,xs) → E(0,xs), 1 step.
- E(k,1::xs) → E(k+1,xs), 3 steps.
- E(k,0::xs) → D(k,1::xs), 7 steps.
- E(k,[]) → D(k,[1]), 7 steps.
- D(k+1,xs) → D(k,0::xs), 3 steps.

Induction on k gives reset; induction on xs gives carry-return. Hence D(0,xs)→D(0,increment(xs)) in 8+6c steps where c counts the initial run of ones. Iteration avoids F1. The paper derivation gives return time 14·2^j−1 for numerical value 2^j (not separately formalized). Independent finite cross-check: node replay.cjs (18,907 cases plus entry).

## Original-source compiler evidence

Recompiled all five dependency sources extracted from accepted original-source artifact 15268397082 (ZIP SHA256 6a902934fd4a9632d76c45352a9d20934d021c9900c628e12dc2ef680079ff64), in this order: Frontier, Symmetry, RootShift, SparseZipper, SweepPumping. Lean 4.36.0-rc2, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, locally compiled both counter sources. Both never theorems and the triangular epoch_time theorem report exactly [propext, Quot.sound]; no sorryAx or native_decide. Source SHA256 pins:

| File | SHA256 |
|---|---|
| Frontier.lean | 63f4c742baf26e8af60a36dc76600c799dd84ef46a1555703a80ba8bc651ee0d |
| Symmetry.lean | b363b3b4cf82a1ce76e4d62b7526beaf8c535b3dd908aa4977d05148e3ebcf3d |
| RootShift.lean | a02d57b8c9412ff09e7dbc7e62024e2c3a9bb8594b71486d2d4dc48227a0a76a |
| SparseZipper.lean | 46d74ebad141d7123d2921086becf7ce42658ae05f010f0862c579c103231b27 |
| SweepPumping.lean | 346daa8772700ee235c8342a1128153c43317dd1724e8f95b5e004e50fbd732f |
| Raw36D122TripleCounter.lean | b94b8523be2d5447e2d31ec5d897b59960f509275f5fdec56b7eced51b99eba7 |
| Raw36D122Triangular.lean | 5fdf263bf9cdb84c2970520468b7565c89328cb57d2f067f382d076bb759c79d |

Next: merge residual solver output with the triangular theorem by exact literal key and source-check the complete 4,868-key bank against the exhaustive tree. No global roster decrement is claimed. The existing semantic generator supports manual-extra rows; insert a theorem only if its key is otherwise missing, and prove definitional table equality at the original source gate.
