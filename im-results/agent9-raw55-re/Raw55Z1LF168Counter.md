# Z1LF leaf 168: exact binary counter
Frozen discovery run: 46849265353. Literal 1RB---1RC1LF0RD1LF1LD0RE0LF0RC1LA0LB; A1 is unspecified. This is the one remaining leaf in the Z1LF child, not a proof of the entire Raw55 parent.

Use the original SweepPumping zipper, with the scanned bit included in the reversed left word. At primitive step 122 the blank-tape run reaches A with left 01 and right 10101011111. The following literal micro-transitions are valid for arbitrary untouched tails. Write X for a left tail and U for a right tail.

* A(0100X,1U) -> A(0X,1101U), cost 5. A(01,1U) -> A(empty,1101U), cost 5.
* A(0000X,1U) -> C(0100X,1U), cost 4. A(empty,1U) -> C(01,1U), cost 4.
* C(0X,110U) -> C(0000X,U), cost 3.
* C(0X,10101011111) -> A(0X,10101011111), cost 4.

Each cap accesses only defined transitions. Encode the lower binary digits least significant first, each as b00, then a terminal 1. In A with scanned 0 and fixed right suffix, carry through successive 1 digits, pushing 110 records. At the first zero (possibly implicit blank), set it to one; in C restore each record to 000, then return to A. Induction on the lower digit list proves a complete increment of cost 8+8c, where c is the number of carried ones including the terminal one if all lower digits are ones. The fixed right suffix is restored; the lower digit list after an all-ones word grows by one zero. The cost is positive, so iteration gives arbitrarily long live prefixes for every completion of A1. This is an all-completion nonhalting proof, independent of the value of A1.

The Lean source is Raw55Z1LF168Counter.lean. Local Lean unavailable (container/Python ClientError); original-source manual gate required. Until that passes the argument is a paper/source candidate, not an accepted certificate. Then the frozen discovery partition must consume this exact leaf to establish the whole Z1LF child.