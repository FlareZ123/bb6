# F03 final two literals: one closed, one exact return problem

## Accepted status

The E1-hole literal `1RB0LF1RC0LB0RD1LB1LE0RB0LA---1LB0LD` is discharged by the original-source-checked affine sweep in F03LastE1Sweep.lean (entry 3026, cycle cost 802+62n). F03OneGraft.lean identifies the exact remaining singleton, and its conditional Cover is accepted by run 47706857722 at 6224cccf31cdc62a016a6753cca5dedc3ba60bda. Artifact 16011566230, SHA256 27ed764797cc0c4609684adbfe8214c2bcd0ec786ee1ab3dbeadf78116d8860d. No F03 unconditional Cover or global decrement yet.

## Last B1-hole literal

`1RB0LF1RC---0RD1RD1LE1RC0LA0RE1LA0LD`

At state A scanning zero, use nearest-first L excluding the scanned bit and R including it. At all observed A0 section returns R begins 00. Write W=(a1 1)...(ak 1), f(0)=10 and f(1)=01, f(W)=f(a1)...f(ak). F03LastB1Return.lean proves arbitrary-tail primitive-step identities:

* Push: R=00 W 10 1^m 0 Y gives L'=0^(m+1) reverse(W) 11 L, R'=00Y, cost 7+2k+m.
* Pop prelude: R=00 W 00Y gives A1, left 1L and right 1 f(W) 01Y, cost 5+2k+sum(2 if ai=0 else 6).
* At A1 the left tokens 01,11,1001 are consumed, prepending respectively 10,01,0100 after the scanned one, at costs 2,6,4. The terminal 101 returns A0 with left 0X and right 000 V (6 steps); terminal 1000 returns with left X and right 00100 V (4 steps); terminal 00 reaches the B1 hole after four steps. Here V is the right tail accumulated by reversing token order, followed by f(W)01Y.
* These alternatives parse any eventually-zero padded section: the right pairs stop at a second zero, the following one run is finite, and the left tokens eventually reach a terminal or hole.

Local Lean 4.36.0-rc2 accepted these proofs against copied minimal matching primitive definitions, with propext and Quot.sound. Original-source CI is requested via the existing raw133-f03-graft workflow, stage return; do not treat this local audit as original-source acceptance until CI passes. The formula matched 237 authentic A0 returns; 50,000 macro returns were simulated without reaching the hole, not a proof of nonhalting.

The next obligation is a correlated invariant on (L,R), not another finite primitive trace. The left parser can be summarized by a 6-state automaton whose modes are ready, virtual initial 1, prefix 0, prefix 10, prefix 100, failure. Transition rows (0,1) are (2,1),(3,0),(5,0),(4,3),(1,0),(5,5); modes 1,3,4 accept infinite zero padding. Reading L from mode 1 characterizes survival of repeated pop effects H. Independent push/pop closure fails: starting L empty, push 011 then H gives L=01, then push 011 gives L=01101 (unsafe in that abstraction). Right-side correlation is indispensable. Finite prefix and full transformation-monoid products tried so far admitted spurious unsafe prepared configurations. Do not claim a counterexample to the authentic orbit.
