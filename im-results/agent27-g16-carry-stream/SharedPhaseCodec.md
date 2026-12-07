# Shared-phase cumulative-mass codec for the G16 anchor

## Mathematical result

Let the input be a finite ordinary grouped word of masses u_i >= 4, with a possible trailing passive mass. The input state x >= 2 is arbitrary, not bounded by the mass of the word. The exact ordinary step is

    f(x,u) = (x+u-2)/2 if x+u is even,
             (x+u+3)/2 otherwise.

Its output is active in the even case; every step emits mass x+u-f(x,u), with consecutive passive outputs accumulated into the next active group. The established five-state periodic envelope uses

    g(L,u) = floor((L+u-1)/2).

New use: start a **canonical envelope at L_0=2 independently of the actual initial state**. For every initial signed-128-bit state x >= 2 and every input of at least 128 groups, the actual state after those groups belongs to [L,L+5]. This does not require the parent block to be periodic, the input state to be recurrent, or the initial state to be bounded by the block's masses.

Proof: for any L >= 2, the five states L+r (r=0,...,4) map bijectively onto g(L,u)+r', and the six-state interval r=0,...,5 maps into itself at the next lower envelope. The exact table, indexed by p=(L+u) mod 2, is

    p=0: 0 3 1 4 2 5
    p=1: 2 0 3 1 4 2.

This is direct substitution in f. The outgoing step is active iff p+r is even. For any b>=a>=2, monotonicity of g and the elementary ceiling inequality give 0 <= g(b,u)-g(a,u) <= ceil((b-a)/2). By induction, two lower envelopes started at x and 2 have distance <= ceil((x-2)/2^n). The actual state is in the five-state interval above the first envelope (it starts at rank zero). For n=128 and x<2^127 the lower-envelope distance is <=1. Hence the actual state belongs to the six-state interval above the canonical envelope. The table then maintains this interval for the entire suffix.

At suffix phase i the rank action for r=0,...,4 is r'=(3r+2p) mod 5. Thus the rank after suffix phase i (zero-based) for a start rank r is

    r_i = (B_i + 3^(i+1)*r) mod 5,

where B_i is the rank after that phase for start rank zero. For start rank 5, it stays 5 until the first p=1 phase, at which it maps to rank 2, exactly the image of rank zero. While it stays 5 it is never active. Consequently the same affine formula with r=0 is correct at **every active output** of start rank 5 as well. Its final rank is recorded separately (5 if it never coalesced).

Write S_i for the total input group mass through absolute phase i, L_i' for the canonical envelope after phase i, and

    E_i = S_i - L_i'.

These coordinates do not depend on the actual initial state. They are nonnegative, since L_1' <= u_0 and induction gives L_i' <= S_i. By exact mass conservation, at an active output the cumulative emitted grouped mass (including all prefix emissions) is

    C_i = x_initial + E_i - r_i.

The emitted group mass is the difference of this coordinate and the cumulative mass at the preceding active output. The passive suffix is x_initial + S_final - x_final - C_final. The trailing passive input is added only to x_final. This covers the case of no active output, and a pending prefix emission is included automatically in the first suffix output.

Therefore a fixed input block can be cached **once for all possible initial ordinary states**, not once per exact boundary state. Store its first 128 input records, shared E_i and original anchor rank per remaining input record, one byte B_i per suffix record, six active bitmaps, the final lower envelope and six final ranks. Replay evaluates only the first 128 input steps and the set bits of the selected suffix bitmap. It neither simulates the passive suffix phases nor materializes separate mass words. The nonnegative E_i fit unsigned 104 bits whenever the total input mass does; otherwise use full signed 128-bit storage. No lossy arithmetic or statistical assumptions enter the representation.

## Why this matters

The latest completed anchor run [46755905023](https://github.com/FlareZ123/bb6/actions/runs/46755905023) used width 7, 5,120 exact packed keys, 3.762 GB compressed storage, and 630,839 cache hits. Width-8 explicit caching risks another phase-multiplicity blowup. Here the width-7 parent key excludes the eighth initial state. A suffix input record needs 18 bytes plus 6/8 byte of bitmap (or 21+6/8 at full width), regardless of whether one, two, four or five distinct steady response states occur. For a five-cycle with 2.5 output records per input on average, separate 15-byte records cost 37.5 bytes/input before compression. Even for a four-cycle with two records/input, the shared representation is smaller before compression. This is a deterministic representation bound, **not** a measured authentic speedup; the observed zstd compressibility and phase distribution determine actual gain. The 128-record warmup is negligible for long parent blocks, but not for short words.

The implementation is phase-envelope.hpp, independent of the anchor cache. It uses exact checked signed 128-bit arithmetic and explicit bitmaps. It is intended for integration as an optional final ordinary layer above Agent8's existing fused cache. The existing zstd path remains untouched.

## Scope

This is an exact new compression/transduction theorem, not an all-depth G16 gate-avoidance theorem or an unconditional Cover. It advances the ability to search the unresolved common orbit without repeating the known prefix. The sixteen original literals remain unresolved. The primary mathematical question remains whether any authentic gate is a power of two.
