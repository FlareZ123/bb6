# A1-hole gap-stack pushdown reduction

Exact key `1RB---_1RC0LF_0RD1RB_0LD1LE_1LB0LE_1LA0RA`.

From blank at primitive move 32, B has empty left and right `1001000100`. Use a finite list g of gap offsets: right = 1 (0^(g0+2)1)...00; the terminal blank has gap class infinity. Left word is arbitrary, nearest first including the scanned bit. D116A1GapStack.lean establishes the exact positive-cost return rules with arbitrary suffixes and explicit blank cases:

* B0, first gap ≥3 (or terminal): pop initial left 0, a leading ones, and one 0 (possibly implicit); insert new right gap a+2 and decrement the previous leading gap (terminal stays terminal).
* B0, j+1 consecutive minimal gaps (offset 0) followed by a larger gap or terminal: replace leading left 0 by 0110 0^(3j)1, consume the minimal gaps and decrement the next gap; a 13-step arbitrary-tail sweep handles the unbounded run.
* B1 with left 11: on minimal gap insert 000 after the 11 and consume one right gap; on larger/terminal gap prepend 0 to left and decrement first gap.
* B1 with left 100: replace 100 by 010, unchanged right; pad the one- and two-bit terminal cases. The only excluded left prefix is 101.

The abstraction keeps the *first three* gap classes 2,3,>=4, padding missing entries with >=4; it retains the entire finite left word plus bottom marker. All unobserved right classes may be chosen nondeterministically. A one-gap or coarse two-gap abstraction is insufficient; the 27-control abstraction closes. D116A1GapPDS.lean encodes 489 finite pushdown rules including intermediate pop/push controls. The 111-state NFA has 547 edges. Its axiom-free certificate checks every rule (p,X)->(q,w): each endpoint of an NFA path from q labeled w is an endpoint of an X edge from p. Consequently a rewrite preserves rejection of bad/acc, by factoring any accepting path at w. Bad accepts all stack suffixes including bottom marker. The initial (2,3,>=4) bottom-only stack is rejected. This is a finite inductive safety proof, not bounded simulation. a1_gap_pds.py independently constructs and verifies the automaton.

D116A1GapSafety.lean proves each concrete macro preserves the abstract invariant, including arbitrary-length pushes and pops and terminal padding. It proves total positive progress on every invariant root, arbitrary successful primitive prefixes from blank, and universal NeverHalts via the repository zipper bridge. Exact module and table alias are prepared for manual-bank consumption; original-source verification succeeded in runs 47683326563 and 47683369295; the theorem is registered in the exact manual bank. No complete D116 Cover or Canonical37 decrement is claimed.
