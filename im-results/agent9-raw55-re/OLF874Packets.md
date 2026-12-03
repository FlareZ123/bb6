# OLF1RA/874: packet section reduction

Target: Raw55 frozen hard leaf `1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB`, missing C1. The current result is an exact unbounded local reduction, **not** a proof of nonhalting or a global cover. Stack words below are nearest-cell-first, left word includes the scanned cell. The source module [Raw55OLF874Packets.lean](Raw55OLF874Packets.lean) extends [Raw55OLF874Macro.lean](Raw55OLF874Macro.lean).

## General packets

Write `P_k = 1(11)^k10100`, `Q_k = 010(01)^k000`, and `V_j = 110(10)^j01111`. Arbitrary finite tails L,R are preserved by

- B(10 P_k L,R) → B(10 L,Q_k R), cost 2k+20.
- B(0 L,Q_(j+1) R) → B(0 V_j L,R), cost 2j+26.

Both follow from the primitive table, via 2-step pair sweeps and fixed boundary moves. The right formula requires a positive alternating-pair count in the packet.

## Section

Set H=0110100, P=P_2, Q=Q_2, V=V_1. The identity `1111 V^n = P^n1111` restores the frame after a right sweep. Exact map:

B(H P^n L,00000 R) → B(10 L,Q^(n+1) R), cost 27+24n.

Whenever a positive-cost turn B(10 L,Q^(n+1) R) → B(0 T,Q^(n+1) R) takes c primitive moves, the total section map is

B(H P^n L,00000 R) → B(H P^n1111 T,R), cost 52n+c+55.

This is a finite-stack statement; when the right tape is blank, padding represents the same infinite tape by the existing macro padding lemma. No claim is made that this is a first return.

Let K_k=111111(01)^k00. Exact choices for the tail L yield the following section transitions (with arbitrary suffix S and right tail R):

| Input tail L | Output tail after H P^n | Primitive cost |
| --- | --- | --- |
| 1^(2k+3)0 S | K_k 1 S | 52n+4k+71 |
| 1^(2k+4)00 S | K_k 111 S | 52n+4k+77 |
| 0 S | 111111 S | 52n+61 |
| 1000 S | 111111111 S | 52n+93 |
| 1100000 S | 111111111001 S | 52n+145 |

These identities are exact for all n,k. Local Lean 4.36.0-rc2 accepted all 17 reported theorem axiom checks in a harness with the copied exact table, zipper-step, run and sweep definitions (no axiomatized hypotheses; reported propext and Quot.sound only). The original repository import closure still needs the pinned source gate. The source module was committed at 1a8e4f1f17754b66c680f58e8889b1bbd08f2a22.

## Remaining mathematical obstacle

The blank computation reaches a right-blank H-prefixed B section, but the listed cases do not cover every left tail. In particular runs followed by multiple alternating pairs require preserving correlations with the right packet stream. A right-only abstraction permitting an arbitrary word over {01,000} during the left sweep is not sound as a *safety proof*: it allows a spurious path of B/0 right words (implicit zero padding)
`0 → 0000000101 → 0100000101 → 00101 → 01101 → 1`.
The actual computation has not been shown to follow this path. Broad independent run-grammar and earlier finite matrix searches likewise do not supply closure. Next derive alternating-tail transfer kernels and a closed section language, then use the existing padding/live-prefix bridge to establish the hard leaf. Do not mark the leaf or Raw55 decided on the basis of these local identities.
