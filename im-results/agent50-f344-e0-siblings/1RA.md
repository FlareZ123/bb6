# E0=1RA: exact new hard-leaf bank
First discovery run 47528591609; successful 1RA leaf-bank artifact 15935903818, SHA256 95f1e0cf732d56a8b8a3ef1f823d477b1d48f1c2ab3ea2ee2210de6e7d6d17ce.
36088 initial open rows; 2 late holes; 20 hard residuals; 8 direct certificates accepted; 12 exact rows remain in remaining_fresh.json.

| id | table | status |
|---|---|---|
|3450|1RB0RC0LA1LB1LD1RA1LE1LA1RA0LF1LD---|original-source Lean accepted 47860823925|
|10718|1RB0RC0LA0LF1LD0RD1LE1RC1RA1LB0LA---|original-source Lean accepted 47529876291|
|11784|1RB0RC0LA---1LD0RD1LE1RF1RA0LF0RB0LE|original-source Lean accepted 47533186027|
|11879|1RB0RC0LA---1LD0RD1LE1RF1RA0LF1RB0LE|original-source Lean accepted 47533186027|
|12307|1RB0RC0LA---1LD0RD1LE1RC1RA1LF0LA0LB|original-source Lean accepted 47529876291|
|23425|1RB0RC0LA1LB1LD0LF1LE1LA1RA0LC0RE---|original-source Lean accepted 47860823925|
|23450|1RB0RC0LA1LB1LD0LF1LE0LE1RA0LC0RE---|two-block sweep proof; original-source gate pending|
|25711|1RB0RC0LA---1LD0RF1LE0LA1RA1LF1RC0LB|two-count sweep proof; original-source gate pending|
|25991|1RB0RC0LA---1LD0RF1LE1LD1RA1LF1RC0LB|two-count sweep proof; original-source gate pending|
|26414|1RB0RC0LA---1LD0RF1LE0LB1RA0LC0RD1LE|open|
|26415|1RB0RC0LA---1LD0RF1LE0LB1RA0LC0RD0LF|open|
|34324|1RB0RC0LA---1LD1RF1LE1RA1RA0LF1LD1LA|open|

10718 (false) and 12307 (true): same right-frontier family after 1053 steps in D. Left zipper P++T, right empty; for every arbitrary suffix L the exact 427-step macro returns P++B++L, with P=001001100110101010010 and B=11010101010101001. Induction gives unbounded executions for both tables. Copied-interface local Lean check passed. Original-source Lean gate 47529876291 passed.

11784/11879: source-accepted shared 40-cell right-zipper growth, state E with left [1]. At steps 1521/1321 respectively, right zipper P++T, P=00110011001, T=111001111111111110011111111111111. For arbitrary suffix R the 1734/1508-step exact macro maps P++R to P++B++R, B=1110011111111111100111111111111001111111. `OneRAFrontierPair.lean`, original-source gate 47533186027. Four of the twelve frozen hard leaves are now accepted; eight remain.

Simulation leads, not proofs: 3450/23425/23450/25711/25991 sweep growing intervals, 26414/26415 share the expanding 110 prefix, 34324 has 100 and 110 blocks.

3450/23425: [OneRASweepPair.lean](OneRASweepPair.lean) gives one four-sweep recurrence for the exact two tables. In E at left blank, nearest-first right runs are 6,8,2+n copies of 6,2. Entries are 523/673 primitive steps. The costs of the four arbitrary-tail transfers are 19/29, 11, 19/29, 11 per inserted block; fixed bridge sums 279/367. Thus the round costs 279+60n and 367+80n respectively and increases the run count by one. Original-source Lean gate [47860823925](https://github.com/FlareZ123/bb6/actions/runs/47860823925) passed.

23450: [OneRA23450.lean](OneRA23450.lean) gives six exact arbitrary-tail sweeps, with two independently variable block counts. From E at the left blank, right word `010 (1110)^(n+2) (1111110)^(m+2) 11` grows both exponents by one in 461+66n+84m primitive steps. Blank entry for n=m=0 is 490. The diagonal n=m gives indefinite growth. Local copied-interface Lean check passed; original-source gate pending.

25711/25991: [OneRA257Pair.lean](OneRA257Pair.lean) gives twelve arbitrary-tail sweeps, with independent block counts, from `E([],11010 (1110)^(n+1) 10 (1110)^(m+3))` to the same family at `(n+1,m+2)`. Entry 540/496, exact costs 622+40n+80m / 590+40n+80m. Diagonal m=2n gives positive growth. Local copied-interface check passed; original-source gate pending.
