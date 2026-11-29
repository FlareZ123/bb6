# Raw43 B0LE/E0=1RA residual 454: direct nonhalting certificate

Table: `1RB0LA_1RC0LE_0RD1RD_1LD0RB_1RA1LF_---1LA`. F0 is the only unassigned entry. The theorem `BB6.Agent38Raw43B0LEE0RAM454.never` proves nonhalting of every compatible completion.

The family starts in A with empty left zipper (implicit scanned zero) and right word
`0^10 11 0^(4n+13) 11000110000 11 (011)^(2n+1) 0^7 110110`.
Entry from the blank root takes 1935 primitive steps. The return from n to n+1 takes exactly 88n+756 primitive steps: five fixed turns of 140,163,180,235,38 steps and four arbitrary-tail sweeps of 40n,4n,40n,4n steps. The original sweepL/sweepR induction proves the unbounded returns; positive costs imply arbitrary live prefixes.

The complete source [Raw43B0LEE0RAM454.lean](Raw43B0LEE0RAM454.lean) was compiled locally with Lean 4.36.0-rc2 (binary SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00). Recompiled Frontier, Symmetry, RootShift, SparseZipper, SweepPumping from accepted artifact 15270127869, all five blob hashes match main f7716d6cdd0b3eb7ea50032a5a58fbc686c60bde. Axioms: first [propext], growth and never [propext, Quot.sound]. No sorryAx or native_decide.

This is a compact structural replacement for the 4252-state, 1373-edge BiDFA candidate in spec_b0le_e1ra.json. Preserve the sorted batch slot for recovery; unaffected shards need not be regenerated. This is not an additional raw machine classification or complete parent Cover.
