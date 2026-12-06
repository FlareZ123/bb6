# OLF1LB/14: accepted packet-language and physical orbit

**Resolved:** [Raw55OLF14Bridge.lean](Raw55OLF14Bridge.lean) connects this language to the genuine blank orbit and proves all completions nonhalting. Original-source gate [47587159684](https://github.com/FlareZ123/bb6/actions/runs/47587159684). [Mathematical result](../../results/2026-12-06-raw55-olf14-packet-carry-agent9.md). The original discovery details below are retained as a derivation.

The exact 19-state DFA and 39-state input/output product certificate in
[Raw55OLF14Language.lean](Raw55OLF14Language.lean) prove that the packet transducer
is total on its accepted language and maps the language into itself. The empty
packet word belongs to the language. This is an unbounded kernel-checked
language theorem, not an extrapolation from samples. Local Lean 4.36.0-rc2:
certOK has no axioms; closed uses only propext, Classical.choice, Quot.sound.

## Candidate physical bridge

Use a for B scanning 0, left far-to-near, right nearest-first.
A recurring B section has left sentinel 1111, then binary digit blocks
0101 (zero) or 0111 (one), then 01; its right side is 1001 followed by
packets P(n)=0^n101, n=0,2,3,5. Both ends are blank padded.
The existing exact B0 returns in Raw55OLF1LB14Return.lean yield the
following proposed scanner decomposition. Stable left base is arbitrary;
mode suffixes (far-to-near) and right prefixes are x=(01,1),
y=(0111,01), z=(0111,0), w=(0,01).
Nonterminal edges emit completed left runs 01^r which later pop as
P(r-2). Exact finite edge costs, in alphabet order 0,2,3,5:

- x: y/[]/6, z/[0]/11, w/[0,0]/7, copy/[2,0]/41.
- y: x/[3]/8, w/[5]/23, copy/[3,0]/43, copy/[3,2]/43.
- z: w/[2]/4, forbidden, copy/[0,2]/15, forbidden.
- w: x/[0]/8, w/[2]/23, copy/[0,0]/34, copy/[0,2]/34.

End-of-word caps emit [2], [3], [0], [0], respectively, with blank
padding. The copy state leaves the remaining packets unchanged.
The omitted transitions would generate packet indices 1 or 4.
The product certificate proves they never occur on an accepted input.

The left carry after scanning implements increment of the block-encoded
binary digits, with sentinel overflow extending the digit list. It consists
of 15-step initialization, 18-step carries through ones, a 12-step zero
cap or a 70-step overflow cap, followed by a rightward sweep of repeated
0101. This is a proposed bridge, not yet a checked theorem for the machine.
The next step is to compose the arbitrary-tail primitive return identities
with the scanner induction and digit carry induction, transport through
the physical configuration semantics, and prove the blank entry.

No OLF leaf has been discharged by this checkpoint alone.
