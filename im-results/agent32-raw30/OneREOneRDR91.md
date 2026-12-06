# Raw30 1RE/1RD row 91: modular run-stack invariant

Literal `1RB0RC1RC1LF0RD1RE1LB0LB1RD1RA---1LD` (F0 missing). See [Lean source](Raw30OneREOneRDR91.lean). Locally kernel-checked exact zipper primitive core through `growth`; source bridge awaiting focused CI at checkpoint.

Let a stack consist of positive unary runs separated by single zeros. All nonterminal runs have lengths 3n+2 and the last has length 3n+3. A right phase is either a solitary run 3n+1 or a run 3n+3, zero, and a stack. Let P=011. The proof uses four typed configurations in state B (left list includes scanned cell):

* Pivot: left is zero followed by a stack, right is a right phase.
* Terminal: left is zero followed by a positive multiple-of-three run, zero, then a stack, right is a solitary 3n+1.
* Sweep: left is a stack, right is a nonsolitary right phase.
* Draining: left is empty or zero followed by a stack; right is zero followed by a stack with at least two runs.

Every phase has a positive, exact primitive-time transition into another such phase. The key identities: forward CEA moves replace each 111 by nearest-first 011 on the left; backward BFD moves replace each 111 by 011 on the right, and cross 110 by 111. B0 consumes an isolated zero then one on its right in three steps, extending the first left unary run by one; its next separator can be crossed in three steps. At a terminal turn, the net effect is to add three left ones without changing the right unary run, and the sweep then processes the left stack. Prepending one or more P packets to any right phase gives a zero followed by a valid stack; prepending 111 to a nonsolitary right phase preserves that class. These identities preserve the grammar for unbounded run sizes and list lengths. The authenticated seed after 193 moves is B with left 0111 and right runs [3,2,2,2,6]. The Lean dependent Transition structure includes the exact run equation and strictly positive cost, so iterating the next phase proves arbitrarily many successful primitive moves. No assumption of periodicity or finite search depth.

This rules out F0 access for every completion of the partial machine, when the full source gate accepts the bridge. It is not a full representative decrement.
