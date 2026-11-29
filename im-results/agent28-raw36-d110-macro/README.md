# Exact A-return system for the remaining Raw36 D110 E0=1RF literal

Target: `1RB0LF_1RC0RB_0RD0RA_0LD0RE_1RF---_1LA0LF`. The sole missing action is E1. This is the final missing candidate key in the later D110 bank as recorded in Agent29's dossier at discovery; the parent audit is an independent obligation. This document establishes a paper-level exact return reduction, **not yet a nonhalting decision or source-kernel theorem**.

At state A let L be the tape strictly left of the head, nearest first, and R be the tape starting at the head, nearest first. Both rays have an implicit infinite zero suffix. X,Y denote arbitrary tails. Concatenation is juxtaposition. The initial pair is (0∞,0∞).

| Condition | New L | New R | Ordinary steps |
| --- | --- | --- | ---: |
| R=1X, L=1^j 0 b Y | Y | b1 0^(j+1) X | j+2 |
| R=0 1^k 0 1 X | 01 0^k 1 L | X | k+3 |
| R=0 1^k 000 X, k≥1 | 0^(k−1)1 L | 0101 X | k+10 |
| R=0000 X | L | 1101 X | 10 |
| R=0 1^k 0010 f X | 1 0^k 1 L | 010(1−f) X | k+8 |
| R=0 1^k 0011 X | — | — | k+4 to E1 query |

Here j,k are arbitrary nonnegative integers and b,f are bits. For every finite-support input exactly one row applies (the k=0 specialization is separate). Every nonhazardous row ends at A without querying E1; no assumption about the hole is needed. These are selected A returns, not necessarily the first A return.

## Derivation

A1 writes zero and moves left to F, which sweeps over the j leading ones on the left, replacing them by zeros; F0 writes one and moves left to A. This yields row 1.

A0 writes one and moves right to B. B1 sweeps k ones to zeros, and B0 writes one and moves to C. C1 writes zero and moves right to A, yielding row 2. In the other case C0 writes zero and moves right to D. D0 scans left over the just-written zero, stopping on the B0-written one; D1 erases it and moves right to E. E0 writes one, moves right to F; F0 writes one and moves left to A. At that intermediate A the head reads one, and another A1/F sweep ends at A on the left of the erased former B0 cell. Its exact cost and resulting word give rows 3–4. In the D1 case, D1 erases the scanned one and moves to E. E1 is the only undefined query. E0 writes one and moves to F; if F1 it erases the bit and moves left to F0, then F0 writes one and moves left to A; if F0 it writes one and moves left to A, followed by the two ordinary A1/F0 actions. This gives row 5 with the same cost in both f cases. The hazard row follows directly after A0, k B1 steps, B0, C0, D1.

The untrusted replay script independently compares the returned full tape and state against primitive simulation on 10,000 consecutive blank-root returns, totaling 30,451 primitive steps. This is a cross-check of the derivation, not its proof.

## Remaining quantifier and useful direction

A full proof amounts to excluding the right-prefix language `0 1* 0011` on every return from the true blank pair. The macro formulation isolates the sole left-to-right correlation in row 1: j and b are determined by the left ray, whereas all other rows operate on the right and push a fixed word onto the left. In particular an abstraction that chooses j,b arbitrarily is unsound as a safety certificate: it admits an explicit spurious E1 path even with 0≤j≤3. Finite prefix, n-gram and several active quotient searches did not yield a certificate at their tested limits. Treat these as search misses, not evidence of halting.

A million-return run is safe and has j≤3,k≤2 in that finite trace. It does not justify imposing those bounds on all time. A source-level return identity and a correlated inductive invariant are separate missing obligations. Do not count this literal as closed until a source-linked all-time theorem is obtained.
