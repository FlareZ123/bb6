# A prepared halting carry and an arbitrary-tail terminal gateway

**New result:** the ordinary exponent-vector hypotheses of the H361/H009/H241
reduction do not imply safety even from a section with all interior
exponents at least two. There is a concrete prepared F1-reaching path,
not merely a spurious abstract transition. This changes the remaining
proof obligation: an authentic-root invariant must exclude an actual
terminal gateway, or establish that a root reaches it. No blank-root
disposition or weighted Cover follows.

## Exact prepared witness

Use canonical table `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`,
left words head-nearest first, scanned bit excluded. Let
W(v) be the concatenation of 1(01)^a for each exponent a.
Start in C0, left 000 W(3,10,2,3,3,5,2,2,0), blank right.
The hypotheses of the terminal-zero left scan in RecursiveFrontier.md hold:
first=3, interiors >=2, final=0. The left scan emits
00 Q(2) Q(2) Q(5) Q(3) Q(3) Q(2) Q(10) P_C(3),
where Q(x)=(01)^(x-2)00110 and P_C(3)=01001100101.
Its primitive left count is 77 (2*30+8+9).
The following exact first-right-exit milestones within the emitted word
were independently checked by primitive integer-tape replay.
Times in this table exclude the preceding left scan.

| Cells consumed | State/z | Exponent vector | Defined transitions |
|---:|---|---|---:|
| 2 | B/0 | 3 | 16 |
| 7 | C/3 | 14 | 367 |
| 12 | C/3 | 8,10 | 556 |
| 23 | C/3 | 32,31,30 | 12339 |
| 30 | B/0 | 9,7,32,31,22 | 14172 |
| 37 | C/3 | 17,7,32,31,18 | 15169 |
| 42 | C/3 | 8,17,7,32,31,14 | 16230 |
| 58 | B/0 | 8,119,32,73,23,0 | 91216 |
| 59 | C/3 | 7,119,32,73,23,0 | 91219 |
| 60 | C/5 | 48,87,895 | 1431110 |
| 61 | C/6 | 48,87,895 | 1431111 |
| 62 | C/7 | 48,87,895 | 1431112 |
| 63 | A/1 | irregular: 0 W(2) 00 W(48,87,895) | 1431127 |

At cell 60 the following input is 110. Two C1 right steps increase z to 7.
The next C0 executes the exact framed 15-step rule on five left zeros,
leaving A with left 01010100 W(48,87,895). This is an actual internal
double-zero defect, not failure of the simulator's vector-size cap.

From the original prepared input, the enclosing exit completes in
1,431,231 defined transitions, giving A with L=0 W(4,3) 00 W(48,87,895).
On blank right the next exits take 1, 3, 79, 1, 3 transitions.
After the 79-step exit the word is 0 W(4,4,1,48,87,895), hence an
interior exponent 1. The next 29-step left traversal reaches F1,
after exactly **1,431,347 defined transitions** in total. The next
partial-machine step is absent. This is a prepared input, not a
blank-root witness and not a score for BB(6).

## Infinite framed gateway

The terminal mechanism has a small exact proof independent of the large
packet arithmetic. For any finite binary tail X, with implicit blank zeros
outside the words, start at C0 with left 0000000 1 X and right
01001100101. After 158 defined transitions the state is F, scanned bit 1,
left tail X and right 1100101001100101001100101. No bit of X is read.
The 159th partial-machine step is absent. This gives an infinite family
of prepared stopping configurations. In particular any carry immediately
before its last Q-packet's final zero with mode C/z7 and continuation
P_C(3) enters this exact gateway, independent of the deeper tape.
The fixed path breaks into 15 (defect creation), 27 (consume P_C(3)),
1+3+79 (barrier repair), 1+3+29 (F1 exposure).

`CarryGateway.lean` states the arbitrary-tail identities in the
repository's SweepPumping Z0/run0 semantics. The same proof body compiled
locally under Lean 4.36.0-rc2 with exact copied Move/PartialMachine/Z0/
move0/step0/run0 definitions (standard propext, Classical.choice,
Quot.sound only). The original-source dependency closure is not yet
compiled: direct GitHub DNS is unavailable locally. Do not claim source
acceptance. The finite prepared witness is independently reproducible
with `python3 carry_gateway.py`; that checker also verifies the framed
158-step gateway with an opaque untouched suffix. The long prepared
trace has not been kernel-checked.

## Consequence for research

The previous normal-packet clock theorems remain valid on their stated
sufficient-capacity domains. However neither unrestricted good(v) nor
any abstraction that includes the prepared witness can imply nonhalting.
The decisive authentic-root question is now whether the late depleted
Q suffix can produce C/z5 after its two zeros, followed by 11 and the
specific continuation P_C(3), or related defect-repair gateways. A
generalized carry model must represent actual zero-run separators, not
silently treat a z>=7 transition as a halt or omit the resulting word.
The three canonical roots are distinct (A, B, D); none is decided here.
