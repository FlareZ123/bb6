# Raw30 C1=0RE, E0=1LA: four new exact nonhalting theorems

**Accepted scope.** Four exact one-hole literals, all previously residual after NGram and symmetric-run candidate discovery, have original-source Lean 4.36.0-rc2 nonhalting theorems for every compatible total machine. This is a local mathematical result, not a complete child Cover or global roster reduction.

## Unbounded alternating sweep with a finite prefix language

For the three literals
```
1RB0LF1RC1LE0RD0RE1LB0RD1LA0LB---0RE
1RB1LF1RC1LE0RD0RE1LB0RD1LA0LB---0LB
1RB1LF1RC1LE0RD0RE1LB0RD1LA0LB---1RB
```
the missing F0 transition is never queried. Write the zipper as (state,L,R), with L containing the current cell followed by nearest-first left cells, and R containing nearest-first right cells. Blank extension is implicit. Let I=11 and P=01. The recurring frame is A, L=0 I^(n+1) 1 V, R=1. From blank the frame at n=0,V=empty occurs after seven transitions. The admissible prefix language V is an eight-constructor family of runs and run pairs with parity-controlled separators (the precise `Good` inductive predicate).

The left scan consumes the long I-run and produces P-blocks on the right. The restoration sweep rewrites the short separators and transfers P-blocks back to I-blocks. All variable-length loops are proved by induction over their repeat count. In particular, `close` proves that for every n and every Good V there exists Good V' and a strictly positive finite run from frame(n,V) to frame(n+1,V'). No assumption about empirical tape lengths or an eventual periodic orbit is needed. The three variants differ in the implementation of the A-on-11 macro, but share the same invariant.

Source: [Raw30ZeroREOneLASweep.lean](../im-results/agent32-raw30/Raw30ZeroREOneLASweep.lean), accepted [run 46863694469](https://github.com/FlareZ123/bb6/actions/runs/46863694469), source [f99bc37](https://github.com/FlareZ123/bb6/commit/f99bc37d15670a41529b04d60d49d205d8cf99b6). Exported theorem aliases `BB6.Agent32Raw30ZeroREOneLASweep.V21.never`, `V22.never`, `V24.never`.

## Period-three counter: exact safe seed reaches even invariant

Literal `1RB---1RC0LF0RD0RE1LB0LA1LA0RB1LD0RF` has the missing A1 transition. With P=001, W=111010, define A2(n) as A with L=011 P^n, R=1, and A4(n) as A with L=01111 P^n, R=1. The proof does not assert all such frames are safe. The key two-sided bounce in state B sends L=1 P^k, arbitrary R to L=0 P^(k+1), the same R, via exactly 6(k+1) assigned transitions. Leftward pairs of P-blocks become W-blocks; the rightward sweep consumes them and restores an enlarged P-register. The leading-one side condition is required for the left scan.

The checked macro theorems include:
- A2(2j+2) -> A2(4j+8) in a strictly positive number of transitions;
- A4(2j+2) -> A2(4j+8);
- A2(4j+3) -> A2(11j+14), A4(4j+3) -> A2(11j+14);
- A2(4j+5) -> A4(11j+15).

The blank seed reaches A2(5) after 84 transitions and then follows A4(15), A2(47), A2(135), A2(377), A4(1038), A2(2080). Thus it enters the positive even invariant. For the subsequent epoch index k, n_k=2084*2^k-4. The proof is of unbounded existence of assigned transition prefixes, hence NeverHalts for every completion. Other A4 seeds with n=1 mod 4 can query A1; the restricted seed chain is essential.

Source: [Raw30ZeroREOneLAPeriodThree.lean](../im-results/agent32-raw30/Raw30ZeroREOneLAPeriodThree.lean), accepted [run 46865558465](https://github.com/FlareZ123/bb6/actions/runs/46865558465), source [d5da91b](https://github.com/FlareZ123/bb6/commit/d5da91ba0073aa117970bfc170782337657c7413). Export `BB6.Agent32Raw30ZeroREOneLAPeriodThree.never`.

## Integration boundary

At discovery horizon 500 the 0RE/1LA cut has 576961 tree nodes, 22686 open, 21156 NGram, 1472 symmetric-run and 58 hard. Of the 58, 24 finite first-query witnesses, 30 aligned-block candidate certificates and the four kernel-accepted theorems partition the hard list. The [full build](https://github.com/FlareZ123/bb6/actions/runs/46865566967) is pending; only its complete checked Cover can be consumed by the 0RE parent join. Neither the Raw30 parent nor Canonical37 is decremented by this document.
