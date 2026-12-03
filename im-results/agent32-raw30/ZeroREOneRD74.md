# Raw30 / ZeroRE / 1RD row 74: closed two-token tape language

Literal `1RB0LE1RC0LF0RD0RE1LB0RA1RD---0LC0LF`; sole hole E1. Instead of assuming a closed formula for packet lengths, prove closure of a regular family at A.

Use nearest-first zipper q(L,R), L excludes head, R includes head, implicit blank tails. Let P(n)=010 1^n, Q(n)=01011 0 1^n for n>=1. These exact local identities follow from the literal transitions, with arbitrary untouched tails:
* A(P(n)L,01T) -> A(P(n+1)L,0T), 15.
* A(P(n)L,00101T) -> A(P(2)P(n)L,T), 5.
* A(P(n)L,blank) -> A(P(n+1)L,10111), 53.
* A(P(n)L,1T) -> C(1^(n-1)L,10001T), 6.
* C(1L,100T) -> C(L,1001T), 5.
* C(0101L,100T) -> A(0101101L,T), 11.
* C(empty,100T) -> A(P(1),T), 11.
* A(Q(n)L,1T) -> A(P(n+1)L,101T), 22.

The first and sixth identities are schematic in the runs: the displayed explicit 1 is the first 1 of the relevant run and the rest lies in L. The fifth identity pumps the remaining n-1 ones. Combining 6+5(n-1)+11 gives:
* A(P(n)P(m)L,1T) -> A(Q(m)L,1^(n-1)01T).
* A(P(n),1T) -> A(P(1),1^(n-1)01T).
For n>=2, the first is followed by the Q rule, giving a paired left transfer
    A(P(n)P(m)L,1T) -> A(P(m+1)L,1 0 1^(n-1) 0 1T).
The second followed by its n=1 instance gives
    A(P(n),1T) -> A(P(1),0 1^(n-1) 0 1T).

## Invariant and proof

Define two right tokens:
* normal(b)=010 1^b, b>=2;
* bridge(c)=01010 1^c, c>=1.

A configuration is in the family when state A scans zero, L is a nonempty list of P-packets, the first of length >=1 and all remaining lengths >=2, and R is 0 followed by a positive run of ones and a list of the two token types.

One transfer lemma will be used twice. If A scans one, its first left packet has length n>=3, all remaining packets have length >=2, and R=1T with 01T a list of tokens, then repeated paired left transfers followed by the boundary rule reach the invariant with L=P(1). Indeed each paired transfer changes T into 0 1^(n-1) 01T, so 01T acquires a normal token of length n-1>=2. The new first left packet has length m+1>=3. Induct on the finite number of remaining left packets; at the last packet the boundary rule yields 0 1^(n-1) followed by the token list.

From an invariant configuration consume the positive leading right run by repeated 15-step moves. The first left packet now has length n>=2. If the token list is:
1. Empty: use the 53-step blank extension. The first left packet now has length n+1>=3, R=10111, and 01T is the single normal(3) token. Apply the transfer lemma.
2. Begins normal(b), b>=2: the scanned zero followed by this token starts 00101. The 5-step delimiter rule creates a new P(2) before the old P(n), and R begins 1^(b-1). Apply the paired transfer once. The first packet now has length n+1>=3, and R=1 0 1 0 1^(b-1) followed by the untouched token list. Consequently 01T is bridge(b-1) followed by that list. Apply the transfer lemma.
3. Begins bridge(c), c>=1: the same 5-step delimiter rule creates P(2) before P(n) and leaves R=0 1^c followed by the untouched tokens. This is already in the invariant.

Each path is finite, positive, and never queries E1. The blank computation enters the invariant A(P(3),01) at step 78. Thus every completion is nonhalting. [Raw30ZeroREOneRD74.lean](Raw30ZeroREOneRD74.lean) formalizes the exact local identities and inductive grammar. Accepted theorem `BB6.Agent32Raw30ZeroREOneRD74.never`, Lean 4.36.0-rc2, source bf26ba7b3b0749d59946bed75277b6b92c4db9e2, run [47016366895](https://github.com/FlareZ123/bb6/actions/runs/47016366895). Axioms `[propext, Quot.sound]` only. Artifact 15677996416 SHA256 `a0f6b2df2ca8e73fd6fe1623fdaff7f230a22ad0fde9e5468b7041f5846260ad`. Parent integration pending.
