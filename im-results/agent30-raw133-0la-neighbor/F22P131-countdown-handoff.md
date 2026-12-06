# F22 P131: complete counter invariant

**Locally kernel checked, source acceptance pending.** For exact literal
`1RB0LF1RC---0RD0RB1LE0RA0LA0RC1LE1RE`, the new
[F22P131Sweep.lean](F22P131Sweep.lean) proves `BB6.Agent10F22P131Sweep.cover B`
for every B (all compatible completions are nonhalting).
The blank-start section is reached after 31 primitive steps by the
previous [countdown source](F22P131Countdown.lean).
Local Lean 4.36.0-rc2 with the accepted compiled dependency closure
15811454601 checked the complete theorem with axioms
propext, Classical.choice, Quot.sound only. Full repository source audit
and exact receiving integration remain separate gates.

Let P=001, A=101, U=0001; encode the little-endian left binary bits
as Z=001001 and O=001011. At an A section, a width-w counter of value b
has inclusive right word U^p v U^q (v a bit, trailing zeros immaterial).
For b>0, the arbitrary-length sweeps give exactly these counter updates:
- v=1: (b,p,1,q) -> (b-1,p,0,q).
- v=0, q>0: (b,p,0,q) -> (b-1,p+1,1,q-1).
- v=0, q=0: (b,p,0,0) -> (b-1,p+1,0,0).

The token transfer pushes U as V=0011 in four steps and pops V in six
steps, restoring the right prefix after the marker is cleared by a
binary decrement. For b=0, all w binary pairs are popped, giving the
outer blank-left A section with right A P^(2w-1) U^m, where m=p for v=1
and m=p+1 for v=0 (q=0 required). The exact initialization of this
outer section gives a new width w+1 counter of value 2^(w+1)-2, p=0,
v=(m>0), q=m-1 truncated at zero.

The inductive guard is w>=2, 2q<=b for v=1 or 2q<=b+1 for v=0,
and p+b+2<=2^w. The three positive-counter rules preserve it.
At b=0 the guard forces q=0 and the budget gives m<=2^w, enough for
the next initialization. Every transition uses a positive number of
defined primitive steps. This establishes all-time nonhalting from the
actual entry; no finite-orbit or assumed eventual-counter behavior.

The sampled full-sweep formula in the previous handoff follows at paper
level from tracking the number of v=1 decrements, but the committed
Cover deliberately proves the stronger safety invariant directly rather
than requiring a separate exact section-to-section formula. No global
Canonical37 decrement is claimed.
