# Raw45 B1=1RA/A1=0LC: complete binary-counter mechanism for the 18 hard representatives

**Status:** paper-level original-table nonhalting argument for every one of the 18 unresolved representatives in the saved [sibling discovery](Raw45R1A-sibling-discovery.json), key `0LC`. The companion [exact replay](Raw45R1A0LC-counter-replay.mjs) checks all 18 blank entries, symbolic sweep and put packets, 234 reset examples (13 per table), and 180 even-to-even epochs for N=4,6,...,22 (638,462 primitive moves in the epoch tests). The identical JavaScript functions were executed in the connector runtime; the standalone Node file has not been separately executed. The general argument below uses arbitrary untouched tape tails and induction, not extrapolation from these samples. No Lean closure has yet been compiled for these new recurrences. The generated five-hole Cover and the global Raw45 Cover are still unaccepted.

Parent: `1RB0LC_1RC1RA_0RD---_1LD1RB_------_------`. The saved search reports 559 splits, 9870 translated cycles, 262 n-grams, 2650 last-hole leaves and 76 OPEN occurrences, partitioned into 38 E/F pairs. Twenty representatives already have recorded affine sweep families; the remaining 18 are handled here. State E/F exchange preserves the literal parent, so the same proof transports to the other 18 cylinders, subject to the existing source conjugacy theorem. All 18 tables below have one undefined row; every transition in the argument is a defined row, hence each compatible total completion inherits the infinite blank run. This is a genuinely unbounded decision argument for the hard cylinders, not a decision for the entire five-hole cylinder without the remaining tree certificates.

## Shared counter

Use ordinary tape semantics: the left word includes the scanned cell, words are infinitely zero-padded. Translation of the tape is immaterial. Write P(N) for state A on the rightmost of N contiguous ones, all other cells zero. For every table, the blank run enters P(4) after exactly seven moves: A0, B0, C0, D0, D0, D1, B1.

Let b be the fixed number of ones to the left of the least-significant digit (b=2 except in the F0=0RB/F1=1LF case, b=1). The abstract counter state Q(k,W) is A scanning the first bit of W, preceded by b+2k contiguous ones, with blank cells further left. W is a concatenation of two-cell digits 11 (one) and 01 (zero), followed by an arbitrary physical suffix. The right digit is the least significant. We describe W in physical left-to-right order, i.e. least significant first.

* Put: Q(k,01R) -> Q(k+1,R) in two moves A0,B1.
* Reset: Q(k,11R) -> Q(0,(11)^k 01R) in a k-dependent number r(k) of moves. The scanned one is changed to zero, the already consumed low digits remain ones, and the head returns to the first digit.
* Overflow: Q(k,00...) -> P(b+2k+4) in seven moves A0,B0,C0,D0,D0,D1,B1, when the remaining right tape is blank. In particular if the physical run before the blank has length M=b+2k, the new run has M+4 ones.

For the reset, A1 writes 0 and moves left to C. There are four implementations:
1. **pair**, b=2: C1,E1 are a two-step left transfer of 11 for arbitrary tails. Starting after A1 there are 2(k+1) ones. At C0, the three-step turn C0,D1,B1 resumes A after the first two ones. Thus r(k)=2k+6.
2. **defect**, b=2: C1,E1,E0,F0 transfer 11 left in four steps for arbitrary tails (the first two actions erase the pair, the last two restore it). The same C0,D1,B1 turn gives r(k)=4k+8.
3. **single sweep**, b=2: either A1,C1 enter E with E1 a one-cell left transfer; or A1,C1,E0 enter F with F1 a one-cell left transfer. The turns E0,F0,C0,D1,B1 or F0,D1,B1 give r(k)=2k+8.
4. **base1**, b=1: A1,C1,E0 enter F with F1 a one-cell left transfer; F0,B1 turn to the first digit after one fixed one. Thus r(k)=2k+6.

These are exact framed transition identities. In particular, at the end of every reset the number of previously consumed pairs is zero and the arbitrary suffix R is unchanged. The same reset identity holds for a terminal single one followed by blanks (the separator may be blank because no reset action reads it).

For r(k)=a k+c, define T(m) by T(0)=0 and
```
T(m+1)=2 T(m)+r(m)+2
T(m)=(a+c+2)(2^m-1)-a m.
```
Induction gives Q(0,(11)^m R) -> Q(m,R) in exactly T(m) steps: use the m-digit countdown with suffix 11R, reset at k=m, use the m-digit countdown with suffix 01R, then put the zero. This is the source-independent version of [Raw45CounterPump.counter](Raw45CounterPump.lean). If the least significant digit starts zero rather than one, the same traversal costs T(m)-r(0) for m>=1, because the first reset at k=0 is omitted.

## Even-phase entrance

For each pair variant, start with P(N), N even >=4. A1 followed by (N-2)/2 left-transfer packets and a final C1 takes N moves, reaching E on the first blank immediately left of the old run. The old rightmost one has been cleared. The right tape is (1)^(N-1) followed by zero. The following finite boundary turns are fully specified by the table below. Each row's last column is the new conceptual run length M **if the first digit is filled to one**; z=1 means that first digit is actually zero. After c additional moves the state is Q(0,W), with b=2 fixed ones, m=floor((M-2)/2) complete digits and possibly a terminal single one if M is odd. These finite turns only inspect the first three right-hand ones (N>=4) and preserve the arbitrary remaining suffix. They can be checked directly on E with blank left and right 111R.

The table entries are the exact C1/E-row/F-row strings (remaining transitions are common as in the parent; trailing --- denotes an undefined row).

| C1 | E row | F row | c | M-N | z |
|---|---|---|---:|---:|---:|
| 1LE | 0LF1LC | 0LB--- | 8 | 2 | 0 |
| 1LE | 0LF1LC | 0RA--- | 4 | 0 | 0 |
| 1LE | 0LF1LC | 0RB--- | 8 | 0 | 0 |
| 1LE | 0LF1LC | 0RC--- | 5 | -1 | 0 |
| 1LE | 0LF1LC | 1LA--- | 4 | 2 | 1 |
| 1LE | 0LF1LC | 1LB--- | 8 | 2 | 1 |
| 1LE | 0LF1LC | 1RD--- | 5 | 1 | 0 |
| 1LE | 1LF1LC | 0RD--- | 4 | 0 | 0 |
| 1LE | 1LF1LC | 0RE--- | 6 | 0 | 0 |
| 1LE | 1LF1LC | 1LA--- | 4 | 2 | 0 |
| 1LE | 1LF1LC | 1LB--- | 8 | 2 | 0 |
| 1LE | 1LF1LC | 1LC--- | 5 | 1 | 0 |
| 1LE | 1LF1LC | 1RB--- | 3 | 1 | 0 |
| 1LE | 1LF1LC | 1RC--- | 7 | 1 | 0 |

For the defect table `C1=0LE,E=1LF0RE,F=1LC---`, the A1 and (N-2)/2 four-step left-transfer packets leave C on a single one at the left boundary. The six-step C1,E0,F0,C0,D1,B1 boundary turn reaches Q(0,W) with b=2, M=N+1 and z=1. Total entrance cost 2N+3. The terminal one is single, not a two-cell digit.

For the two single-sweep tables `C1=1LE,E=0LF1LE,F=0RC---` and `C1=1RE,E=0LF---,F=0RD1LF`, the same reset transfer/turn applies to P(N) regardless of parity, clearing the rightmost one. It reaches Q(0,W) with M=N-1, b=2, z=0 in N+5 moves.

For base1 `C1=1RE,E=0LF---,F=0RB1LF`, the corresponding entrance always has M=N-1, b=1, z=0 and costs N+4 moves.

## Even-to-even recurrence

For b=2 let m=floor((M-2)/2), where M is the conceptual length after the entrance, with m>=1 whenever z=1. Count down the m two-cell digits using T(m)-z*c_reset, where c_reset=r(0). If M is even, this reaches the blank overflow, costing seven additional moves and returning to P(M+4).

If M is odd, the countdown instead reaches the terminal single one, exactly P(M). Its reset returns to the first digit, clears that terminal one, and leaves m full one-digits followed by blanks. This reset costs M+3 for pair tables, 2M+2 for defect, and M+5 for single-sweep tables. A second T(m) countdown and seven-step overflow reach P(M+3). Thus all b=2 tables return to an even P with strictly larger N. In explicit notation, let e(N) be the entrance cost specified above and h(M) the odd-phase reset cost. The exact epoch is:
```
M even: N' = M+4, E(N)=e(N)+T(m)-z*r(0)+7.
M odd:  N' = M+3, E(N)=e(N)+2*T(m)-z*r(0)+h(M)+7.
```

For base1 the first entrance from even N has M=N-1 odd, with (N-2)/2 complete digits (b=1), so the full count and overflow reach odd P(N+3). The next entrance from P(N+3) has M=N+2 even, with N/2 full digits and a terminal single one, so its count ends at even P(N+2). The combined exact epoch is
```
N' = N+2,
E(N) = (N+4)+T((N-2)/2)+7+(N+3+4)+T(N/2).
```

Every N' is even, at least N+2, and every epoch has strictly positive duration. Since the blank start reaches P(4), induction yields arbitrary-length genuine live prefixes using only defined rows. Any compatible completion therefore never halts. No claim about the time of an unspecified halting completion is required. For the E/F-swapped tables use the same state permutation of the whole proof.

## Integration and limits

The remaining engineering gate is the original-source Lean proof and exact generated `Cover` for this five-hole parent. The paper argument deliberately uses zero-padded tape equivalence, unlike the raw finite-list `Z0` representation; an implementation must either prove the padding transport or choose exact left/right marker lists in every macro. The source `never_of_growth` bridge cannot consume the trimmed replay outputs directly. Do not replace this gap by a native computation claim. Extend the existing sibling generator and dispatcher after the original-source certificate is accepted; do not create a new workflow. No global Canonical decrement follows from this paper argument.
