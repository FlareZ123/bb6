# H231 terminal repair: exact bounded number of paired-map calls

This refines the remaining obstruction in PairedReturn.md. We do not assume that a terminal feedback is always safe.

Start at any stable empty-B root whose ordinary scan has terminal residue2 (all prior Y runs even and not 2 mod3). Apply its virtual +3 A initiation. All preterminal deposits are words over gaps 1 and2, with the paired form established in PairedReturn.md. Contract the terminal Y run by A3 until residue2, then apply ATerm2. Its D_k either appends a final gap2 (k>=3), or increments the existing last gap (k=2). In the latter case k=2 is possible only for the initial block with no earlier contractions or deposits, hence the left word is empty and stays empty.

Thus after ATerm2 the left word is either empty or a word V2 over gaps 1/2. Its right word is XXYYYY. The next A3 (k=2,m=4) increments the final2 to3, or leaves empty unchanged; A1 (k=3,m=1) appends2, producing V32 or just 2. ATerm0 (k=2) gives B with right Y^6. The immediately following B2 yields B(V2,XXY^6) in the nonempty case, or B([],XXY^6) in the empty case. All of these transitions are safe, counted by the established local macros. In particular the first terminal feedback alone cannot create a gap4.

## Repair induction

Let N be the number of left gaps at this first post-feedback B state. Until the first *nested* terminal-feedback A call, maintain:
1. every interior gap is in {1,2};
2. the head gap is in {0,1,2,3};
3. a zero head gap has right prefix XX; a 3 head gap is from a B0 increment and an immediately completed paired transfer;
4. every stable B right Y run is even, every X run has length>=2.

Proof: B1 pops one gap. B2 pops one gap and decrements its predecessor, introducing a head0 only from predecessor1. At B0, remove that head0 and increment its predecessor, which is 1 or2; thus new top is 2 or3 (or the word is empty). The right word starts XX and all Y runs are even, so the arbitrary-left paired theorem applies if its scan is nonexceptional. That exact positive-count A-to-B transfer preserves the entire left word. B3 then pops its top3 without modifying the preceding gap, preserving the stable right grammar. None of these steps creates a 4. Every B operation strictly reduces the left gap count, while a nonexceptional paired transfer leaves that count unchanged.

Therefore **a terminal-feedback episode starting from empty B either returns safely to empty B after at most N B operations and floor(N/2) further A paired-map calls, or encounters a nested terminal-feedback A call.** The latter is the only missing branch, not an alleged halt. Each A call is triggered by B0 after B2, consuming two distinct gaps. The bound counts outer operations, not primitive steps; the exact primitive clock is available from the local macro and paired map.

This is an arbitrary-word theorem, not a finite-root observation. It yields an exact algorithm for the first nested-feedback gate: construct the initial deposit from run counters, perform the fixed terminal feedback and B2, then scan the deposited left stack once in reverse with right paired-map calls at the 12 defects. Stop immediately at the first undefined paired-map call rather than executing huge primitive sweeps or treating a domain exit as a halt.

Prepared roots can reach nested feedback, and some ultimately create adjacency, so the theorem does not decide H231. A source-level induction over this repair invariant and a stronger relation at nested entries are the next useful proof tasks. The sixth authentic episode was repaired computationally; no claim that its pattern is permanent.

## Closed single-block terminal subfamilies

For stable empty-B root R=Y^(6h+2), virtual k=2, the terminal prologue gives L=2^(2h), R'=XXY^6, cost 3+ (13+15*(2h-1) when h>0, else 0) + (21 when h>0, else 19) +41. All 2s pair off by B22; hence exact safe return with right (YYXX)^h XXY^6, additional cost6h. This includes h=0 and the actual initial root.

For R=X^2Y^(6h+2), virtual k=4, terminal prologue gives L=1 2^(2h+1), R'=XXY^6. Pair-remove h pairs; then B2 decrements the remaining 1 to0, prepending XX. B0 pops that zero and reaches A([], XX(YYXX)^h XXY^6), cost5 after the pairs. If h>0 this right word has a nonterminal Y^2 stopper; if h=0 it is X^4Y^6, whose terminal residue is0. In either case the paired theorem returns to empty B, so the entire exceptional episode is safe with exact counted formulas. These arbitrary h results do not depend on finite replay; they close the first nested gate in these two single-block families only.
