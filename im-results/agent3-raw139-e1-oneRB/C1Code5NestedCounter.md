# C1=0RB residual: nested binary counter, with exact carry costs

**Status:** new unconditional mathematical nonhalting proof for the exact one-hole cylinder, not yet a source-certified Lean Cover. This resolves the last mathematically undecided code-5 leaf in this dossier (the other three were previously source-certified in run 46320929274). It does not yet close the entire replay tree.

Exact literal: `[7,20,11,2,14,5,24,16,1,7,12,0]`.

| State | 0 | 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1RC | 1LA |
| C | 1LD | 0RB |
| D | undefined | 0LE |
| E | 0RA | 1RB |
| F | 0LD | 0LA |

The only hole is D0. We will prove it is never read. Notation: digit Z=00, digit I=01, transient digit J=10. A word of these pairs is interpreted little-endian when used as binary digits. A sentinel is a single one, not a pair; its following tape suffix can be arbitrary. Coordinates and all shifts below refer to the current configuration. Every macro has finite positive time, inspects only its specified cells, and preserves the untouched tape outside them.

## Three parameterized macros

**Increment T(k).** E scans a one marker, followed by I^k Z and an arbitrary suffix. The macro returns to E on the original marker and changes I^k Z to Z^k I, without changing the suffix or left tape.

**Unwind U(a).** E scans zero, with a one immediately on its left, followed to its right by Z^a I and arbitrary suffix. The macro returns to E two cells left of its original head (the symbol there is arbitrary and is not executed). It clears the preceding one, preserves the scanned zero, and restores the whole right tape. In particular the cleared pair becomes Z, and the input right word Z^a I is unchanged.

**Overflow O(a).** E scans a one marker, followed by I^a and a one sentinel. The macro returns to A on the same marker, preserves the marker and sentinel, and changes I^a to Z^a. It does not inspect the left tape or anything strictly after the sentinel.

We prove U(a), O(a) for all a >= 0 by simultaneous strong induction. The increment lemma T(k) uses only U(j) with j<k, so it is available for k<=a in the induction step. All finite suffix calls below are proper smaller-width calls.

### Increment from available unwind macros

E1 advances to B. For each leading I, B0 writes one and C1 writes zero; this changes I to J and advances two cells to B. On the first Z, B0/C0/D1 writes 01 and exits left E, on the final bit of the last J (or on the original marker if k=0). The tape now contains J^k I.

For k>0, the final bit of the last J is zero and its preceding bit is one. Apply U(0) to clear that J and return two cells left. Then U(1) clears the preceding J, and so on up to U(k-1); the right words are respectively I, Z I, ..., Z^(k-1) I. The endpoint is E on the original marker and the word is Z^k I. The cost is

    T(k) = 4 + 2k + sum_{j=0}^{k-1} U(j).

The k=0 macro is just E1, B0, C0, D1. Every D transition is D1, not D0, because C0 enters D immediately on the one just written by B0.

For a fixed width a, an E1 marker followed by a binary digit word of width a and a one sentinel can therefore count from any value v<2^a-1 to the all-I word using these increments with k<a, never touching the sentinel. Let G(a) be the total cost of counting from value 1 to 2^a-1 (G(1)=0); it is finite by ordinary induction on the remaining integer difference.

### Base U(0), O(0)

In U(0), the local pattern is `1 [E:0] 01`. The six transitions E0,A0,B1,A1,F0,D1 return E two cells left, clearing the left one and restoring 01. D1 is guaranteed by the input left one.

In O(0), E1,B1 return A on the marker, leaving the immediately following one sentinel unchanged. This costs two.

### Inductive overflow O(a), a>=1

Assume U(j) and O(j) for j<a. E1 and the a B0/C1 pairs change I^a to J^a. B now scans the sentinel one. Execute B1,A0,B1,A1,F1. This clears the last J to Z, leaves the sentinel unchanged, and enters A at the final bit of the preceding J (or the original marker when a=1). Including the initial scan, this costs 2a+6.

If a=1 we are done. Otherwise, the configuration at an intermediate boundary is A on the zero of a remaining J, with j cleared pairs Z^j to its right followed by the sentinel, where 1<=j<a. A0,B0,C0,D1 create a one marker at the current head and digit word I Z^(j-1) to its right, with E on the marker. The preceding one of the current J is untouched.

Run the finite width-j counter from value 1 to its all-I word using increments T(k) with k<j. Apply the already proved O(j) to return A on the marker with Z^j to its right. A1 erases that marker and enters F on the preceding one (the first bit of the current J); F1 clears it and enters A two cells left of the previous head. This has cleared one more J, leaving Z^(j+1). Repeat for j=1,...,a-1. The iteration is finite and does not inspect the original marker's left tape. The last A lands on the original marker with all a pairs cleared and sentinel unchanged. Thus O(a) is proved, with cost

    O(a) = 2a+6 + sum_{j=1}^{a-1} (6+G(j)+O(j)).

No D0 occurs: D only appears in the local creation sequence on the one B0 wrote, or in the already proved smaller macros.

### Inductive unwind U(a), a>=1

Start from E scanning zero with a preceding one and Z^a I to the right. The five local transitions E0,A0,B0,C0,D1 enter E on a new one at the original head plus one. Relative to this shifted marker, the right tape consists of a binary word I Z^(a-1) of width a followed by the original final one of the I as sentinel. The original scanned zero and its preceding one are unchanged.

Run the width-a counter from value 1 to all-I; every increment has k<a and so uses only previously established U(j). Apply the just-proved O(a). This restores the shifted right word to Z^a followed by the sentinel, with A scanning the shifted one marker. Finally A1 clears the marker and moves F onto the original scanned zero; F0 moves D onto the preceding one; D1 clears that one and enters E two cells left of the original head. The right word Z^a I is restored exactly, and the left one has been erased. The cost is

    U(a) = 8 + G(a) + O(a).

This proves U(a). The strong induction is well-founded: O(a) only uses U and O at smaller widths; U(a) uses O(a) after it has been proved, and U at smaller widths. All calls use exactly the stated local boundaries, with arbitrary external suffix and prefix. This completes the all-width argument.

## Authentic root and nonhalting

From the completely blank tape, A0,B0,C0,D1 reaches E on the one at initial coordinate 0 after four steps; the right tape is I followed by blank pairs. At every E-on-marker checkpoint the right tape is a finite little-endian binary representation with at least one I, followed by infinitely many Z. The number of leading I pairs is finite. T(k) applies to the first Z and increments that integer by exactly one, preserving the marker and all more significant digits. By induction there are arbitrarily many positive-time returns to E on the original marker, with no D0 query. Every completion of D0 follows this same infinite authentic orbit, so all 25 completions are nonhalting. No finite observation is used as the inductive premise.

## Exact carry time (optional quantitative consequence)

The finite costs satisfy G(a+1)=2G(a)+T(0)+T(a) for a>=1, by splitting the binary count around the central carry at 2^a-1. Also O(1)-O(0)=6=U(0), and O(a+1)-O(a)=8+G(a)+O(a)=U(a) for a>=1. Therefore T(a)=O(a)+2a+2 and, from U(a)=8+G(a)+O(a),

    U(a+1)=3U(a)+2a-2

for a>=1; it also holds at a=0 since U(1)=16 and U(0)=6. Solving this linear recurrence gives

    U(a) = (11*3^a - 2a + 1)/2,
    T(k) = (11*3^k - 2k^2 + 12k + 5)/4.

For example U(0..5)=6,16,48,146,442,1332 and T(0..5)=4,12,30,80,228,672. The companion regression independently simulates U and O for widths 0..10 and exact authentic increment checkpoints. These finite checks supplement, but do not replace, the strong induction proof.

Next: formalize the three macros in the original zipper semantics. The remaining E1=1RB hard leaf is code 22; no global parent decrement is claimed here.
