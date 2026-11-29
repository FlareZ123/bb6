# Three exact Raw132 LD nonhalting certificates

The three files in this directory are independent local proofs of the residual partial-machine families, using the repository's original zipper semantics and compatibility theorem. Each `cover (B : Nat) : Cover (WeightedBound B) table` works for arbitrary B, so the parent assembler can use its own bound.

| Residual | Codes (FAR order) | Proof idea | Blank entry step |
|---|---|---|---:|
| 1RE/758 | [7,23,11,12,13,23,17,0,14,19,6,24] | E-hub binary counter with parity-controlled overflow; even overflow increases width by 2 | 102 |
| 1RE/13256 | [7,20,11,1,13,24,17,22,14,19,12,5] | Every E zipper returns to E in positive time; aligned double sweep never takes the unresolved transition | 4 |
| 1LF/1684 | [7,20,11,1,13,24,17,15,14,22,2,16] | A-hub paired tail grammar and increasing alternating prefix | 2107 |

For 1684, in zipper notation the hub has q=A, empty L, and R = 1(01)^k 000 11 U where U is a concatenation of aligned pairs 00,01,11. Decompose the initial run of 11 pairs, with length n+1 (including the mandatory pair), then turn on 0b or implicit blanks. With W the unconsumed aligned tail, the new suffix is 1111 W if n=0; if n>0, it is 11(01)^(n-1)0011 W. Both are 11 followed by a paired tail. The new k is k+2. The source proves the complete arbitrary-tail sweep sequence by composition of checked two-step transitions, including the empty residual case. The blank entry is checked by decide, not an external trace assertion. The result is not dependent on a bounded FAR search.

## Acceptance and reproduction

Lean 4.36.0-rc2, with the compiled original Raw133 dependencies from accepted CI artifact 15297282276 (ZIP SHA256 0fabc57b4c75b5e2cdf49c37b6c6a4c2e3a8adeb373e0786d69565e98e909819). Unpack, set LEAN_PATH to extracted tmp/a46-raw13, run lean on each file. Every audited `never` depends only on propext and Quot.sound; every `cover` depends on propext, Classical.choice and Quot.sound. Fresh-source CI integration into the parent remains to be done by its assembler.

Exact file SHA256:
- Raw132LD758.lean: 548f65829aa5f38beb56aad03ade6db6827e571927b46da57d21a37db76e22be
- Raw132LD13256.lean: 5e2105be954a6667aaba6525d667543c39670aad0b6d7df4951ff0e4091d85ba
- Raw132LD1684.lean: 767156f0ab07b14ff305103aeb9d06804862ee4d9b0776e421ef28c43416a7ca

The remaining 1RE/1759 residual was assigned to Agent47. These certificates do not themselves establish parent coverage or the BB(6) upper bound.
