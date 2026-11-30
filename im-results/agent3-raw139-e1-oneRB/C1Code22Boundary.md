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

[C1Code22Physical.lean](C1Code22Physical.lean) adds the right-zero padding lemma and total trace iteration. Its `cover_iff_safe` theorem is an exact equivalence between the original physical-tape `Cover NeverHalts machine` and avoidance of D0 at every macro index. A hole yields an exact halting witness for the completion setting D0 to halt, with score trace.steps+1. Original-source audit [46367685370](https://github.com/FlareZ123/bb6/actions/runs/46367685370), commit f518d44629e3291a889a8d703bc435dea2882795, passed. No unconditional Cover is asserted.

## Finite regular certificate reduction and remaining obstruction

Backward regular reachability is natural in the physical word
reverse(L) E R. Union the preimage of the two dangerous cylinders
under the exact nine-case rational transduction. A finite-depth
exclusion is not a proof; an inductive overapproximation disjoint
from E1010* or an exact infinite-language invariant would close
all 25 completions. Initial experiments reach over 5,000 minimized
DFA states at depth 30 without hitting the authentic root; the
languages have not stabilized. Unrestricted prepared right suffixes
can actually reach D0, so treating a fixed observed renewal prefix
as universally safe is invalid. The next work is stronger closure, not more primitive traces. For example, the prepared (not authentic) configurations E([],00100101) and E([],0010010011) reach D0 after 12 and 15 macro iterations, respectively.

[C1Code22Rational.lean](C1Code22Rational.lean) formally expresses every successful macro as one of 19 rational rewrite rules in the word reverse(L) E R. [C1Code22Regular.lean](C1Code22Regular.lean) proves RegularCert.cover: a deterministic automaton with finite relations for bad-language inclusion, valid prefixes, repeated rewrite loops, pure-left parity and root-zero rejection yields a Cover NeverHalts for the exact one-hole machine. This is a conditional theorem, not an exhibited certificate. Original-source run [46369933869](https://github.com/FlareZ123/bb6/actions/runs/46369933869) at ecf1fe9646d3fcef58b5b8ba8823f835fb91aad1 succeeded; compiled artifact 15354236576, SHA256 56b9bb6981ba64f0fda7010314c8f2cc9951a6d32cf3841d5e37de8f41c28db3.

Reproduce backward search with python3 backward.py 30 and counterexample-guided DFA synthesis with python3 ice.py 12 24 1000 (requires libz3.so.4). The full transducer-product check in ice.py is unbounded in word length, but the solver search is not guaranteed to find a witness. Searches found none; larger models timed out. finite_cert.py converts any candidate [L,R] into the exact finite closure relation tables for the Lean interface and rejects invalid candidates. It is a new Python utility, not yet exercised on a successful candidate, and final kernel proof construction remains necessary.

Direct SMT synthesis (direct.py) additionally implements a finite sufficient condition using shared F/C loop relations. The 2/4 and 3/6 left/right sizes returned UNSAT; 4/8, 6/12 and 8/16 reached the 300-second timeout. These results concern the encoded sufficient condition only, not impossibility of other invariants. Reproduce with `python3 direct.py 3 6 300000`.
