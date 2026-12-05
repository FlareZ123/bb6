# Two exact 0LF translating pumps

For each table, the right tape is empty, the head reads the first bit of the left tape, and the untouched tail is arbitrary. Q(P L) -> Q(P X L) in exactly k primitive steps. Authentic entry after t transitions is Q(P S). Both direct reduction lemmas and unbounded growth inductions passed local Lean (propext only). Original-source bridge pending CI.

- 5240: table 1RB0RC0LA0RA1LD0RB1LE---0LF1LB1LA0LD; t=2238, k=336, state B, P=0000000101010100000000101000, X=0101, S=000000010101010000000000001010000101.
- 5271: table 1RB0RC0LA0RA1LD0RB1LE---0LF1LB1LA1LD; t=1575, k=1005, state C, P=0001000000000010000000101000, X=0010100000100000001010101, S=0010100000001010100000001000001000001010101.
