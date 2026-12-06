# Remaining F03 literal: exact initial macro atoms

After source-accepted two-obligation cut 47639345527, consider first remaining machine 1RB0LF1RC0LB0RD1LB1LE0RB0LA---1LB0LD (E1 hole). At A, nearest-first left includes scanned bit, right is 0Y. Direct framed primitive traces give, for arbitrary untouched X,Y and j>=1:

- L=111X -> L'=10X, R'=01Y, 7 steps.
- L=1100X -> L'=X, R'=01000Y, 4 steps.
- L=1101X -> E1 query after 3 defined moves.
- L=100 1^j 0 X -> L'=1X, R'=01 0^(j-1)100 Y, j+9 steps.
- L=10 1^(j+1) 0 X -> L'=1X, R'=01 0^(j-1)100 Y, j+7 steps.

For the last two, the first performs A1,F0,B0,C1 then B1 exactly j+1 times; the second A1,F0 then B1 exactly j+1 times. Both finish B0,C0,D0,E0. Thus the formulas follow from the literal B1 leftward zero-writing sweep, not just examples. The next cases 1000 and 1010 instead pass through D1 into a rightward B0,C0 scan. Their interaction with right blocks needs a different decomposition than the solved pair G_m.

Exploratory one-million-step orbit shows extensive left periodic 10110100 and right 0100011001; neither is an invariant yet. The other remaining machine 1RB0LF1RC---0RD1RD1LE1RC0LA0RE1LA0LD exhibits left 1111011011 or 00001111011011, right 0100100111011101 or 000100011101. Derive a macro section with exact arbitrary suffixes, then investigate self-dilation; do not infer safety from samples. Both literal Covers remain open.
