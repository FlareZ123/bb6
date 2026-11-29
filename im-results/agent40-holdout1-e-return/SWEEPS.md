# Regular return and sweep relation

The exact E-return rules can be encoded as a synchronous finite-state relation on a padded physical tape word. Symbols a,b are 0,1 strictly left of the head; c,d are 0,1 strictly right; X denotes E1, Z E0, Y A1. The tags change when the head moves across cells. All outside contexts are copied, and any finite computation segment admits enough external zero padding. See regular.py for the explicit direct and scan transducers. A finite differential test matched all 2,048 short E1 stack pairs. This is not a proof by enumeration.

To remove repeated left returns, use checkpoints where L=1^c T and T begins 00 or 011. The T=010U rule shifts the head strictly left: in right-to-left orientation
`X b^c a b a U -> c d^(c+1) X b U`.
A sequence of these is rational because the new virtual E lies on the original b, with one virtual b immediately left on the original a. At that pending state, another move outputs `(b,c)(a,d)(b,d)*(a,d)` and leaves another pending state; stopping outputs `(b,X)(a,b)`. Maximality is enforced by the destination checkpoint filter. Every such sweep is finite, since it moves strictly left across a finite number of ones. Compose checkpoint identity, one E return, sweep, and checkpoint identity. The resulting relation has 1,276 reachable construction states; deterministic pair-label minimization gives 58 states including dead state and 105 live edges. Differential regression matched 1,536 short checkpoint pairs.

An invariant is now a language I of normalized checkpoint configurations containing the seed bXd, excluding Z, closed under the pair relation on sufficiently padded words. Checking closure of any DFA I is a finite product-graph search. This reduces a potentially long sequence of primitive moves to a compact exact transducer.

## Further exact macro families

At E with L=1 and R starting in 1, the right scan first consumes 101, pushing left block A=010 on base 01. A right run of length 2 with one zero gap to the next run pushes A; a run of length 3 with one zero gap pushes B=0101. Define P as an arbitrary concatenation of right blocks 110 or 1110. A full left-pop sweep processes the reversed A/B stack, because L=1^c A Q maps to L'=1 Q and L=1^c B Q maps to L'=11 Q, in each case prepending 1^(c+1)0 to R. The base 01 maps to L'=1 with the same prepend.

Consequently two exact families follow (implicit zero padding, X denotes the unchanged tail here):
* If R=P 1^a 0 X, a>=4, the right scan terminates at the fourth one of the first exceptional run, and the left sweep returns to L=1 with R'=110 P 1110 1^(a-4) 0 X.
* If R=P 10 1^a 0 X, a>=1, the scan reaches the singleton followed by one zero and a new run. The A0/B1 path merges that singleton into the next run; the left sweep returns to L=1 with R'=110 P 1^(a+2) 0 X.

These are word identities for arbitrary P, including mixed 110/1110 blocks. The exceptional double-gap and right-edge cases still need closure; no decision is claimed. Orbit snapshots strongly suggest nested repeated passes with long odd runs, and the two families explain their growing leading 110 prefixes. Do not infer nonhalting from these two cases alone. Fixed bit-window closure and bounded-depth backward widening admitted spurious halt predecessors, so the next step should use stronger block invariants or higher-order sweep rules, not merely increase primitive step limits.