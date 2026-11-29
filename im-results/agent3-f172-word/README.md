# F172: exact finite-word return map

Active community holdout (29 Nov 2026), literal:
`1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB`.
Codes: [7,14,11,9,14,7,22,16,0,18,24,6].

The relative tape consists of a finite strip of pairs (variable bit, 1), surrounded by blank. At the section, E is on the variable bit immediately before the final (0,1) pair. The head-relative state is (reversed left bits, scanned bit), with exactly one final zero bit to its right. From blank, five primitive steps reach the two-bit word 00. 

**Locally kernel-checked**, Lean 4.36.0-rc2: F172Word.lean gives a complete unbounded return map. All arbitrary-context local transition identities are definitional equalities except the blank-tail equality; arbitrary lengths handled by induction. Theorem next_sound: next returns a successor reached in strictly positive primitive time or an actual F0 halt. Theorem nonhalt_iff_word: blank-run infinitude iff all iterates of next from seed are defined. Both axioms exactly [propext, Quot.sound]. The source bridge to BB6Coverage is a separate task. No nonhalting classification yet.

Important new boundary rule: if the left sweep reaches the blank odd cell, parity changes. Phase C has left ray 01 c1 l and right pair b1 r. Processing b=1 takes 2 primitive steps, finalizes c, and leaves pending 0; processing b=0 takes 8, finalizes !c, and leaves pending 0. Entry takes 5 or 13 steps depending on first old variable bit; exit on blank takes 11. This yields a total finite-word return map, including left growth and every halt boundary.

A faster derived string implementation and multi-period compression will be added separately. No inference about actual infinite orbit from finite simulations.
