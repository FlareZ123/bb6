# A ternary counter proves nonhalting of Raw56 leaf 22935

## Theorem

Every completion of `1RB0RF_1RC1RE_0RD1RA_1LD1LE_1RC0LE_---0RD` (frozen Raw56 E1=0LE open index 22935, F0 unspecified) is nonhalting.

At state C, let the left word excluding the head be 11. The head-inclusive right word is
```
1^(4+3n) P_s D_d W
```
where n is natural, s,d each lie in {0,1,2}, and W is an arbitrary finite concatenation of four-bit digit words 0000, 0111, 0001. The prefix and leading-digit words are:

| index | P | D |
|---:|---|---|
| 0 | 0000111111 | 0000111 |
| 1 | 0111111111 | 0111111 |
| 2 | 0001111111 | 0001111 |

The exact blank execution after 546 steps has n=4, s=0, d=2, W=0111.

## Exact transition theorem

Every such configuration has a positive-time return to this language, with n increasing by one. The seven exhaustive transitions and their original primitive costs are:

| condition | update | cost |
|---|---|---:|
| s=0 | s:=1 | 12n+41 |
| s=1 | s:=2 | 12n+39 |
| s=2, d=0 | s:=0,d:=1 | 12n+75 |
| s=2, d=1 | s:=0,d:=2 | 12n+73 |
| s=d=2, W=(0001)^m 0000 T | s:=0,d:=0,W:=(0000)^m 0111 T | 12n+10m+97 |
| s=d=2, W=(0001)^m 0111 T | s:=0,d:=0,W:=(0000)^m 0001 T | 12n+10m+95 |
| s=d=2, W=(0001)^m | s:=0,d:=0,W:=(0000)^m 0111 | 12n+10m+97 |

Thus this machine implements a nested little-endian ternary increment, with no upper limit on carry depth or word length. The proof uses independent universally quantified sweeps for the n and m parameters, fixed finite framed identities with arbitrary untouched tails, and an inductive digit grammar. The three carry cases exhaust all finite words by structural induction; no sample-based generalization remains in the theorem. Positive time closure and exact entry imply all-time liveness; the original compatibility theorem transfers it to every total completion.

## Reproduction

[Lean source](../im-results/agent1-raw56/le/Raw56LE22935.lean.gz.b64) and [unpacker](../im-results/agent1-raw56/le/unpack_22935.py). Unpack to Raw56LE22935.lean; SHA-256 469d77a26f2105115e725556237097e5d801398af0548490ec56e9e350b13c25. Original accepted dependency closure: run 46231209206 artifact 15297793101, ZIP SHA-256 50e4def2cc0bcb763397837867972a683dec535a2cb6d3f83f4aeac5bd5218be. Use Lean 4.36.0-rc2 and LEAN_PATH pointing to the closure.

Local kernel check passed: BB6.Agent11Raw56.LE22935.entry depends only on propext; epochStep and never depend on propext and Quot.sound. No sorryAx or native_decide. Hosted integration remains separate. Together with the 22924 proof, the hard 1RC roster has two unsolved literal leaves, 22925 and 22928. No complete 1RC Cover or global decrement is claimed.
