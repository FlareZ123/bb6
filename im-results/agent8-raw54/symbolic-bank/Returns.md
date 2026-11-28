# Raw54 E1=1RD symbolic complement: 183 new source-checked Covers

## Exact scope

The ordered 187-table complement of the durable 440 FAR roster is in remaining187.txt. The 163 affine-return certificates from synth.py and emit_bank.py, 14 finite two-stack certificates from rle.py and emit_rle.py (parameters in rle.log), and six composed return certificates below were all checked locally using Lean 4.36.0-rc2 against the original-source dependency slice artifact 15258411262. Every individual Cover theorem has only propext, Classical.choice, Quot.sound. These 183 distinct one-hole tables account for 4,575 normalized completions. The remaining exact indices 58,66,69,170 have prior finite-halt/SixBlock proofs and are the subject of a separate literal-roster join. This is not the complete Raw54 child yet.

## Non-affine nested returns

All words are nearest-first; the scanned cell is in the left word, and unspecified cells are zero. Write X(n) for state A, empty left stack, right stack 10 1^n for index 56. Let D(a,j) have state D, left stack 00 1^(a+2) (01)^j, empty right. The literal symbolic proofs establish:
- X(4k+1) -> D(0,2k+2) in 7+8k steps; X(4k+3) -> the same in 9+8k steps.
- D(a,j+1) -> D(a+3,j) in 33+10a steps, valid with any untouched suffix.
- D(a,0) -> X(a+3) in 7+3a steps.
Thus X(n) for every odd n returns to X(6k+9) for k=floor(n/4); the output is odd. The blank entry X(3) occurs at 10 moves. The proof of infinite liveness uses positive-cost returns and is not an extrapolation from finite traces.

Index 126 instead uses F(n) with the same tape pattern and state F; D(a,j) has 00 1^(a+2) (011)^j 01111 on the left. Each inner iteration consumes one 011 block and adds four ones in 33+10a steps; the final 01111 adds six ones in the same cost. F(3k+3) -> D(0,k), F(3k+4) -> D(2,k), F(3k+14) -> D(14,k), the last via a special double-zero bridge of 197 steps valid for all suffix repetitions. The exact returns yield n'=4k+9,4k+11,4k+23 respectively. F(8)->F(15), F(11)->F(19) are finite checked exceptions. Every n>=8 returns to another n>=8; blank entry F(9) is at move 81. Note F(5) actually queries the hole; excluding it is essential.

## Four modulo-five epoch variants

Indices 177,178,180,181 use B(n)=state B with left 01 and right 1^n. For n=5k+c with c=3,4,5,6, the increments are respectively 6,2,3,4. Starting at B(3) at step 10, the sequence 3 -> 9 -> 11 -> 15 -> 18 repeats with +15. The four-step epoch from n=15k+3 takes exactly 278+336k (177,178) or 258+312k (180,181) moves. The residue 2 mod 5 is deliberately excluded; it queries the missing F0 transition in synthetic configurations.

## Reproduction

Use the exact checker ../Raw54SymbolicSweep.lean and original Lean source dependencies. Run synth.py remaining187.txt census.jsonl 5000 (clean output), then emit_bank.py census.jsonl gen 6. Run emit_rle.py stackgen using the pinned rle.log; rle.py can re-discover the parameters. Raw54StackInvariant.lean is a local adaptation of agent32's FastBiDFA and agent1's trie checker; the lazy run-length graph discovery and context quotient are adapted from agents4/11. Run macros.py and nested.py with absent quad.jsonl/nested.jsonl, then emit_macro.py and emit_quad.py. The hand-composed final modules macro/Raw54Return56.lean and macro/Raw54Return126.lean are included. Compile Raw54SymbolicBank.lean, Raw54StackInvariant.lean, generated bank shards and All, generated stackgen modules, macro/Raw54Returns.lean, macro/*Macros.lean, then macro/Raw54Return{56,126,177,178,180,181}.lean in that dependency order. All proof checks use decide +kernel or explicit induction over original semantics. No native oracle. The 163-bank roster hashes remain as in README.md.

Current boundary: local proof compilation, no new CI acceptance or root Cover claim. Preserve the exact literal leaf roster and compose the parent audit before any global decrement.
