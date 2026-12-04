# OLF1RA/874: packet section reduction

Target: Raw55 frozen hard leaf `1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB`, missing C1. The current result is an exact unbounded local reduction, including a six-phase nonneutral carry through a following zero-tail cluster; it is **not** a proof of nonhalting or a global cover. Stack words below are nearest-cell-first, left word includes the scanned cell. The source module [Raw55OLF874Packets.lean](Raw55OLF874Packets.lean) extends [Raw55OLF874Macro.lean](Raw55OLF874Macro.lean).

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

These identities are exact for all n,k. Local Lean 4.36.0-rc2 accepted all 17 reported theorem axiom checks in a harness with the copied exact table, zipper-step, run and sweep definitions (no axiomatized hypotheses; reported propext and Quot.sound only). Original repository source-closure gate [47218400544](https://github.com/FlareZ123/bb6/actions/runs/47218400544) passed at 1207bca82408e7fc6c92d9e736b869e6dafd79a2. The source module was committed at 1a8e4f1f17754b66c680f58e8889b1bbd08f2a22.

## Remaining mathematical obstacle

The blank computation reaches a right-blank H-prefixed B section, but the listed cases do not cover every left tail. In particular runs followed by multiple alternating pairs require preserving correlations with the right packet stream. A right-only abstraction permitting an arbitrary word over {01,000} during the left sweep is not sound as a *safety proof*: it allows a spurious path of B/0 right words (implicit zero padding)
`0 → 0000000101 → 0100000101 → 00101 → 01101 → 1`.
The actual computation has not been shown to follow this path. Broad independent run-grammar and earlier finite matrix searches likewise do not supply closure. Next derive alternating-tail transfer kernels and a closed section language, then use the existing padding/live-prefix bridge to establish the hard leaf. Do not mark the leaf or Raw55 decided on the basis of these local identities.

## Heterogeneous cluster substitution and flagged turns

The key improvement over fixed P^n is the exact substitution for arbitrary lists of neutral clusters. Let C(a,b)=1^a(01)^b00. For k,j≥0, B10 transports C(2k+4,3j+1) into a right packet and B0 restores it. The restored word has a rotating four-one frame, so the resulting section substitution is

    C(2k+4,3j+1) -> C(6,k) C(4,0)^j

with exact combined left/right cost 4k+48+68j. This holds for arbitrary heterogeneous lists, not just repeated P. Theorems in [Raw55OLF874Heterogeneous.lean](Raw55OLF874Heterogeneous.lean) (`section_word`) give an exact H-section return conditional on a turn preserving the entire coded right stack; the entry/exit overhead is 55 primitive steps. The central 60-step transport pumps three alternating pairs using left frame 11 and right frame 0100000, inserting 100101. See [Raw55OLF874Alternating.lean](Raw55OLF874Alternating.lean).

A second unbounded class handles a residue-two cluster followed by a flagged run, without using or changing any of the existing right packet stack. Define S=011001, TS=011110, K=00001001001. Left transport of C(2k+4,3m+2) finishes at B1 with right packet 01001001 S^m (01)^k000; the flag 10 makes the exact 35-step K frame. The 43-step D1 kernel on K inserts 0 1^9 0, and a right 8-step S sweep inserts TS. Consequently, in section coordinates (after restoring the four-one frame), the exact tail maps are

    C(2k+4,3m+2) 10 1^(2s+2)0 L
        -> C(6,k) C(4,0)^m C(9,s) 1 L
    C(2k+4,3m+2) 10 1^(2s+3)00 L
        -> C(6,k) C(4,0)^m C(9,s) 111 L

The respective core turn costs are 4k+156+68m+4s and 4k+162+68m+4s; add 55 plus the heterogeneous neutral-prefix cost to obtain full section cost. These are `coreEven` and `coreOdd` in [Raw55OLF874FlagTurn.lean](Raw55OLF874FlagTurn.lean). The second case requires two zero bits after the odd flagged run. Local harness compiled all modules with ordinary Lean axioms only. This is still partial: flagged odd runs followed by alternating tails need more transports. The residue-zero branch now has the exact two-cluster carry below. No coverage decrement is asserted.


## Positive residue-zero carry and six-phase follower

The previously untreated nonneutral class C(2k+4,3m+3), with k,m≥0, transfers in cost 2k+75+60m to a **one-bit** left frame B(1 L, Y S^m (01)^k 000 R), where Y=0101001001 and S=011001. This is not a neutral packet; attempting to restore it as one loses the left/right correlation.

For a subsequent zero-tail cluster C(a,0), a≥1, uniquely write a=6t+r with t≥0 and 1≤r≤6. The exact new rule consumes the entire following cluster, retaining arbitrary left suffix L and right suffix R. Its additional cost, control and right-prefix are:

| r | Additional primitive cost | Control | Right prefix A_r |
|---:|---:|---|---|
| 1 | 112+72t | B | 00001001001 |
| 2 | 87+72t | B | 010101001001 |
| 3 | 168+72t | B | 0101001001001 |
| 4 | 99+72t | B | 01010101001001 |
| 5 | 106+72t | F | 101001000001001 |
| 6 | 103+72t | B | 0100001000001001 |

Thus the combined exact transition is

    B(10 C(2k+4,3m+3) C(6t+r,0) L, R)
      -> q_r(L, A_r S^t 001 S^m (01)^k 000 R).

The new file [Raw55OLF874ZeroCarry.lean](Raw55OLF874ZeroCarry.lean) proves this as `cascade` for all natural k,m,t and all arbitrary finite tails. The proof factors into (i) the residue-zero transfer `left0`, (ii) an alternating right bounce through 001 and a parity-dependent feed, (iii) the existing 65-step entry and 60-step pump per three pairs, (iv) six fixed boundary computations, and (v) the word rotation (01) W^n X=S^(n+1). The extra six input ones induce 12 extra pair-sweep steps and 60 pump steps, giving the 72-step increment without finite extrapolation.

**Evidence boundary:** Lean 4.36.0-rc2 accepted `left0`, `consume`, and `cascade` in a copied-definition harness with the exact primitive table, move0/step0/run0, sweep and prior alternating lemmas (all proved, not axiomatized). Each reported only propext and Quot.sound. Source blob 2ed5e486c8a0d2cc9b70462bb239f35b5af940a6 matches the locally checked module byte for byte. Original-repository dependency-closure acceptance is not yet established. The new rules advance the previously uncovered multi-cluster transport case; they stop at a general B or F carry, not at a restored H-section, and do not establish nonhalting.

**Next mathematical edge:** extend these six carry states across arbitrary subsequent clusters (including positive alternating tails) or prove a closed language for the authentic section orbit. In particular the r=5 F control must not be conflated with a B control. Use the existing exact macro/section bridge; the ultimate objective remains a complete all-completions leaf Cover.
