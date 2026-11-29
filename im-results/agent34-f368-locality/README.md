# F368: a 121-cell finite-factor obstruction, including suffix and phase

## Result

The original one-hole table is `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`. Use the exact A-at-right-blank return reduction of [F368-sweep](../agent45-raw0-far/F368-sweep.md), with six-cell blocks U=010101 and V=010001, nearest-first left tape, and monic binary polynomial P encoding the block word (leading coefficient 1 is the sentinel, not a tape block).

A prepared configuration with suffix AA=0101 and pending phase has **all its physical 121-cell factors admitted by genuine A/right-blank configurations with that same suffix and phase**. This includes windows crossing the marked A head, left-only windows, and windows reaching either blank exterior. Yet the prepared configuration halts at D1 by the exact valuation-4666 hazard established in [F368ValuationHazard](../agent45-raw0-far/F368ValuationHazard.lean) and the generated [F368MarkerWitness proof](../agent45-raw0-far/f368_witness_gen.py). Thus any forward-inductive nonhalting invariant whose restriction to these A/right-blank states is given solely by allowed local factors of width at most 121 (even conditioned on this exact suffix and phase) cannot include the blank orbit. The conclusion is conditional on the stated hazard theorem's source validity; no claim of full kernel checking of this new obstruction.

This is a limitation of **factor-only** abstractions, not of arbitrary finite automata, positional or length-dependent predicates, X-adic residues, or all inductive invariants. The prepared state is not asserted reachable. It does not decide the F368 leaf or the BB(6) bound. A return-map invariant must include all canonical return states; an existential invariant permitting arbitrary skipped returns is not necessarily subject to this argument.

## Construction and proof

Let X=1+z over F2, K=21. Genuine return rounds 62,93,95,251,279,295,935 suffice:

* All 21 length-K binary words with exactly one 1 occur as block factors. Round 95 has at least 23 leading zero blocks, so also supplies the all-zero factor and head anchor.
* Round 62 has 22 consecutive zeros immediately before the suffix block string t=1100000011001101010011010101010 (31 bits). Preserve t and at least K-1 zero blocks immediately preceding it. All seven states have the exact physical suffix AA, pending phase, and blank right tape.
* Independently replaying the literal original table through all 935 returns takes 12,044,821 primitive steps, checking the complete tape and A state at every return. This finite check does not trust the polynomial simulator to establish reachability.

For each exponent r of a nonzero term of R=X^4666 + T, where T is the polynomial with coefficient string t, choose an exponent e congruent to r modulo 8192. Choose all e at least |t|+K-1 and mutually separated by at least K. Arbitrarily large lifts exist. Set P=T+sum z^e. In F2[z], z^8192=1 modulo X^8192, hence P=X^4666+X^8192 Q = X^4666(1+X^3526 Q). The last factor evaluates to 1 at z=1, so P has exact valuation 4666, not just a lower bound. It is monic; the highest lifted exponent is the sentinel. Its tape is a head-anchored sparse prefix with isolated V blocks separated by at least K-1 U blocks, followed by the preserved tail. The construction permits infinitely many such prepared words by taking further well-separated lifts.

A physical window of length 6K-5=121 intersects at most K six-cell blocks. Any window in the sparse portion is contained in the expansion of an admitted all-zero or single-one block factor. Head-crossing windows are supplied by the head anchor. Windows crossing into the tail, or through AA into the left blank exterior, are supplied by the tail anchor: its K-1 zero blocks before t are enough to preserve every such window. Right tape is blank. This proves the local containment for every such lift, not merely the concrete numerical instance. Shorter windows extend to width 121 on the bi-infinite tape, so are also admitted.

The specific deterministic greedy lift has degree 98,321, prefix-bit SHA256 ee83721d68f552e4c2e7f5d3f008df904d0ab6b2573ea4e0ad1a98c178c3adad. Direct independent factor enumeration finds 425 distinct prepared left windows (all among 10,325 observed) and 123 head/right windows (all among 557 observed). The certificate additionally checks the polynomial identity and odd quotient parity.

A factor-only invariant accepting the seven authentic configurations must accept the prepared one. If the invariant is forward closed and excludes halting, this contradicts its proven fatal valuation. It cannot be repaired merely by including the current suffix or pending/clean tag. A promising stronger direction is to preserve a genuinely nonlocal polynomial residue or prove an all-time bound on the pending-phase runs at the corresponding suffix, rather than spend more search on small local closures.

## Reproduction and proof status

Run `python im-results/agent34-f368-locality/local_certificate.py`. The script imports the existing independent exact polynomial/suffix model, cross-checks its block output and step counts, replays the original table using a separate primitive simulator, verifies the sparse-lift identity, and enumerates marked physical factors. It prints the exact seven P values, round/tick positions, factor witnesses, and sparse exponents. It needs only Python 3.

The hazard theorem from the F368 family has local Lean acceptance (Agent22's generated proof, original relevant declarations, no added axioms); complete generated original-source closure is not asserted here. This note gives a paper proof plus exact finite evidence for the new result. The new formal goal is to produce a small source-checked certificate for the seven authentic return states and the containment relation, then compose with the valuation hazard.
