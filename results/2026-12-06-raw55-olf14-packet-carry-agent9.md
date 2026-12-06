# An inductive packet transducer and binary carry for Raw55 OLF1LB/14

**Theorem.** Every completion of the partial six-state binary machine
`1RB1RE_1RC0LA_0RD0RA_1LD0RE_0LB0LF_1LB---`
is nonhalting on the blank tape. In the repository's exact model this gives
`Cover (WeightedBound 0) (fromCodes [7,19,11,0,13,1,14,17,4,20,6,24])`.
This is a local cylinder of 25 possible completions, not a global BB(6)
upper bound.

## Physical orbit and invariant

Write `a` for the B/0 head, left word far-to-near and right word near-to-far.
At time 175 the authentic blank computation reaches a root of form

`1111 D(ds) 01 a 1001 W(as)`,

with one zero digit and empty packet word. Here the binary digits are encoded
as 0101 (zero) and 0111 (one); the nearest digit is the least significant.
The packet alphabet is P_n = 0^n101 for n in {0,2,3,5}. The earlier
[19-state language certificate](../im-results/agent9-raw55-re/Raw55OLF14Language.lean)
proves that the packet transducer is defined on every accepted word and
maps accepted words to accepted words. Its empty seed is accepted.

The new [physical bridge](../im-results/agent9-raw55-re/Raw55OLF14Bridge.lean)
proves an exact positive-cost root-to-root orbit for every finite digit
list and every accepted packet word. Initial three moves enter scanner mode
x and push a fixed 011 run. Scanner edges use arbitrary untouched contexts;
an emitted packet P_n is stored on the left as 01^(n+2), then restored to
the right in 15+3n moves. A structural induction on the input word
composes finite edges, the true implicit-blank end caps, and the arbitrary
number of emitted runs, preserving their order.

After the scan, a fixed left run produces the carry marker. Clearing a one
digit costs 18 moves, setting the first zero costs 16, and sentinel overflow
into implicit blank costs 74. Each cleared digit is reconstructed by an
eight-move right sweep; the cap costs five. The proof handles arbitrary
numbers of one digits and arbitrary suffixes, including overflow. The next
digit list is the recursive `inc` (overflow appends a fresh zero), while
the packet suffix becomes the transducer output. Thus every accepted root
returns to another accepted root in strictly positive finite time.

No bounded trace is used for the unbounded step. The exact entry is checked
by reduction; the return theorem uses structural induction and original
`run0` composition, then `never_of_growth` transports to the full machine
semantics. The resulting `never` theorem is uniform in the unassigned F1
transition, so the weighted Cover follows without assuming any particular
completion.

## Reproduction and scope

- Original source commit [74a429f95f4071744da51278f7a71b786a953c1f](https://github.com/FlareZ123/bb6/commit/74a429f95f4071744da51278f7a71b786a953c1f).
- Original-source Lean [gate 47587159684](https://github.com/FlareZ123/bb6/actions/runs/47587159684): success; target suffix `.weighted_codes`, standard axiom gate.
- Key declarations: `BB6.Agent9OLF14Bridge.scan_sound`, `carry_sound`, `epoch_closed`, `entry`, `never`, `weighted_codes`.

The proof completes the formerly missing leaf 14 in frozen OLF1LB discovery
run [47421459901](https://github.com/FlareZ123/bb6/actions/runs/47421459901).
Parent replay and simultaneous Raw55 integration are separate proof gates;
do not infer a parent or global decrement from this leaf alone.
