# Code 22: exact E-boundary reduction (not a nonhalting proof)

The final unresolved hard leaf of the Raw139 E1=1RB split is
`[7,17,11,21,14,22,24,16,3,7,18,8]`. Only D0 is unassigned.
The exact transition map is A=1RB/0RE, B=1RC/0RF, C=1LD/1LF,
D=?/0LE, E=1RA/1RB, F=1LE/0LC.

## Nine-case return grammar

Write E(L,R), where L is nearest-first and R head-first; both are
padded by infinite zeros outside their finite representation.
The authentic root reaches E([],101) after four primitive steps.
The following cases are disjoint and exhaustive after right padding.
The suffix s is arbitrary; b is L.headD 0.

| R prefix | Cost | Result |
|---|---:|---|
| 01s | 2 | E(01L,s) |
| 0000s | 5 | E(1L,101s) |
| 0010s | 4 | E(11L,01s) |
| 0011s | 6 | E(L,1010s) |
| 100s | 4 | E(L,101s) |
| 110s | 3 | E(1L,01s) |
| 111s | 5 | E(L.tail,b010s) |
| 101s | 5 + sweep | F on first cell of L, right of that head is 101s |
| 0001s | 7 + sweep | C on first cell of L, right of that head is 0101s |

During a sweep a leading 1 in L is consumed, F toggles to C and
writes 0, C toggles to F and writes 1. The written bit is prepended
to the remaining right context. F on 0 writes 1 and returns to E on
the next cell left. C on 0 writes 1 and moves left to D, which is
a hole iff the next left cell is 0; otherwise D1 writes 0 and returns
to E on the next cell left. The implicit blank cases are included.

Let Good L mean L belongs to (1|01)* in nearest-first order.
Every successful macro preserves Good. The only D0 outcomes from
Good L are exactly:

* R starts 101 and L is all ones of odd length;
* R starts 0001 and L is all ones of even length (including empty).

All other macros return to E, using strictly positive cost at most
|L|+9. This is a complete reduction of the hole question to avoidance
of two explicit regular cylinders by the authentic macro orbit.
It does not by itself prove that orbit avoids them.

[C1Code22Boundary.lean](C1Code22Boundary.lean) proves the exact
zipper traces by induction on L, the Good invariant, parity criterion,
cost bound, exhaustive four-bit-padded classifier, and root entry.
The original dependency closure was accepted by [run 46366343661](https://github.com/FlareZ123/bb6/actions/runs/46366343661), pinned commit `bdcf3952c1345fbb2acc76dcfb95aa1e0f29c97a`. Compiled closure artifact 15352842730 (SHA256 170fe8de28113ccc2ba46928c217661716d75a86bbf8caaca8fe90e0c993cfe4); the selected macro_sound theorem passed the standard-axiom audit.

[C1Code22Physical.lean](C1Code22Physical.lean) adds the right-zero padding lemma and total trace iteration. Its proposed `cover_iff_safe` theorem is an exact equivalence between the original physical-tape `Cover NeverHalts machine` and avoidance of D0 at every macro index. A hole yields an exact halting witness for the completion setting D0 to halt, with score trace.steps+1. The proof elaborated locally against an interface shim; original-source CI is required before acceptance. No unconditional Cover is asserted.

## Productive next step

Backward regular reachability is natural in the physical word
reverse(L) E R. Union the preimage of the two dangerous cylinders
under the exact nine-case rational transduction. A finite-depth
exclusion is not a proof; an inductive overapproximation disjoint
from E1010* or an exact infinite-language invariant would close
all 25 completions. Initial experiments reach over 5,000 minimized
DFA states at depth 30 without hitting the authentic root; the
languages have not stabilized. Unrestricted prepared right suffixes
can actually reach D0, so treating a fixed observed renewal prefix
as universally safe is invalid. The next work is stronger closure, not more primitive traces. The physical source bridge is written and awaits source acceptance.
