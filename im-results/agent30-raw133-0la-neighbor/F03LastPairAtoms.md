# F03 final two literals: exact affine sweep and universal-parser closure

## Accepted status

The E1-hole literal `1RB0LF1RC0LB0RD1LB1LE0RB0LA---1LB0LD` is discharged by the original-source-checked affine sweep in F03LastE1Sweep.lean (entry 3026, cycle cost 802+62n). F03OneGraft.lean identifies the exact remaining singleton, and its conditional Cover is accepted by run 47706857722 at 6224cccf31cdc62a016a6753cca5dedc3ba60bda. Artifact 16011566230, SHA256 27ed764797cc0c4609684adbfe8214c2bcd0ec786ee1ab3dbeadf78116d8860d. The final B1-hole table is now proved nonhalting in `F03LastB1Invariant.lean`, and `F03Closed.lean` consumes that exact residual. Source closure **accepted run 47743196809**, commit 8ac507dfaa430775107579f06ec2787831a0844e, artifact 16026263551, SHA256 4c014f9990f46f77c451fc32bf9d766cd351a3abc27de67f061a3ec31141bf6f. F03 is unconditional at weighted bound 1,000,000; no global decrement is claimed.

## Last B1-hole literal

`1RB0LF1RC---0RD1RD1LE1RC0LA0RE1LA0LD`

At state A scanning zero, use nearest-first L excluding the scanned bit and R including it. At all observed A0 section returns R begins 00. Write W=(a1 1)...(ak 1), f(0)=10 and f(1)=01, f(W)=f(a1)...f(ak). F03LastB1Return.lean proves arbitrary-tail primitive-step identities:

* Push: R=00 W 10 1^m 0 Y gives L'=0^(m+1) reverse(W) 11 L, R'=00Y, cost 7+2k+m.
* Pop prelude: R=00 W 00Y gives A1, left 1L and right 1 f(W) 01Y, cost 5+2k+sum(2 if ai=0 else 6).
* At A1 the left tokens 01,11,1001 are consumed, prepending respectively 10,01,0100 after the scanned one, at costs 2,6,4. The terminal 101 returns A0 with left 0X and right 000 V (6 steps); terminal 1000 returns with left X and right 00100 V (4 steps); terminal 00 reaches the B1 hole after four steps. Here V is the right tail accumulated by reversing token order, followed by f(W)01Y.
* These alternatives parse any eventually-zero padded section: the right pairs stop at a second zero, the following one run is finite, and the left tokens eventually reach a terminal or hole.

The arbitrary-tail calculus passed original-source CI 47708829265 and was rebuilt in accepted closure 47743196809 with only standard axioms. The formula matched 237 authentic A0 returns; 50,000 macro returns were simulated without reaching the hole, not a proof of nonhalting.

The correlated invariant below supplies the complete source-checked nonhalting argument. The left parser can be summarized by a 6-state automaton whose modes are ready, virtual initial 1, prefix 0, prefix 10, prefix 100, failure. Transition rows (0,1) are (2,1),(3,0),(5,0),(4,3),(1,0),(5,5); modes 1,3,4 accept infinite zero padding. Reading L from mode 1 characterizes survival of repeated pop effects H. Independent push/pop closure fails: starting L empty, push 011 then H gives L=01, then push 011 gives L=01101 (unsafe in that abstraction). Right-side correlation is indispensable. Finite prefix and full transformation-monoid products tried earlier admitted spurious unsafe prepared configurations. The stronger invariant below avoids that obstruction.

## Inductive nonhalting proof (7 December; source accepted)

Use the preceding exact macro calculus with infinite trailing zero padding. Define a universal automaton on left words using modes 0,1,2,3,4,5 and the following successor sets on bits 0 and 1:

| mode | 0 | 1 |
|---|---|---|
|0|{2}|{1}|
|1|{3}|{0}|
|2|{5}|{0}|
|3|{4}|{3}|
|4|{1,3}|{0}|
|5|{5}|{5}|

All branches must accept; a finite word accepts exactly when all final modes lie in {1,3,4}. This is invariant under appending blank zeros: the predecessor of {1,3,4} under bit 0 is precisely {1,3,4}. Write G_i(L) for acceptance starting in mode i. The new extra successor at (4,0) is essential: it is a universal obligation, not a nondeterministic choice of a favorable branch.

**Invariant:** at A0, R=00U, G_1(L) and (U starts with 0 or G_3(L)), where the first bit of the empty word is 0. This is a joint stack invariant with only a one-bit right guard. Exact blank entry after nine primitive steps is L empty, R=0010001 modulo blank padding, so both G_1 and G_3 hold.

### Push closure

Write the pushed prefix P=0^(m+1) reverse(W) 11, W=(a1 1)...(ak 1), hence the reversed pairs are (1 ak)...(1 a1). The zero transitions keep modes 1,3,4 within {1,3,4}. On a reversed pair 1a, each of modes 1,2,4 goes to 2 if a=0, 1 if a=1; mode 3 goes to 4 if a=0, 3 if a=1. Thus on any pair the set {1,2,3,4} remains invariant; once a zero occurs every mode is in {2,4}, after which {1,2,4} stays invariant. On the final 11, modes 1,2,4 map to 1, and mode 3 maps to 3. Consequently, if G_1(L) and G_3(L), both G_1(PL) and G_3(PL) hold for every m,w. If w contains any zero, G_1(L) alone suffices for both conclusions. If w consists entirely of ones (including empty w), the push input U starts with 1, since its first pair or the delimiter 10 starts with 1; the invariant therefore gives G_3(L). So every push produces both good modes, irrespective of the next right word Y.

### Pop closure

Read 1L from mode 0, equivalent to G_1(L). Each token 01,11,1001 returns mode 0. At a token boundary the forbidden terminal 00 goes to absorbing failure 5, so cannot occur. A finite left word with infinite zero padding must reach a terminal: tokens consume at least two cells and no infinite token sequence can fit an eventually-zero word. The terminal 101 maps mode 0 to mode 3; hence G_3(X) for its remaining suffix X. The physical result L'=0X has G_1 because mode 1 on zero becomes 3. Its right output starts 000, so no G_3 obligation is needed. The terminal 1000 maps mode 0 to both modes 1 and 3, giving G_1(X) and G_3(X); its physical result L'=X satisfies the invariant regardless of the right output. This proves pop safety for all finite words and all legal right scans, not just authentic examples.

### Consequence and exact receiving Cover

Every section has one exhaustive push/pop parse (scan pairs until the second bit is zero, and consume a finite ones run in a push). Both safe alternatives have strictly positive primitive cost. Starting at the nine-step blank entry, induction therefore gives arbitrarily long defined prefixes of the partial machine without ever consulting B1. All 25 literal completions are nonhalting, yielding `BB6.Agent30F03LastB1.cover` at any weighted bound. The formal proof uses the existing ZEq/StackEq zero-padding transport and exact primitive run transport. `BB6.Agent30Raw133F03Closed.exact_last` identifies the receiving table definitionally, and `BB6.Agent30Raw133F03Closed.cover` closes the entire F03 five-hole cylinder at weighted bound 1,000,000. The five-hole cylinder has 25^5 = 9,765,625 labelled completions. The six-hole parent join and global canonical reduction are separate obligations.

