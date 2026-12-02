# Exact canonical return for H082 (0LC) and H281 (0LE)

The last two members of the nine-table alternating-gap family admit a closed one-stack section as well. Unlike the preceding seven, their right words contain gaps of two zeros. This dossier proves that those gaps can be handled without a second persistent stack or a possibly nonterminating inner scan.

Literal tables: `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---` and the same prefix with `0LE---`. The initial canonical section C(202) is unchanged at 32 successful primitive transitions.

## Extended right domain and common scan

Represent a right word as a first run a preceded by the scanned mode (zero or one), then runs separated by one or two zeros. Trailing blanks are implicit. At each leftward A1 scan point a=2. Write Q for the run list obtained from the right by shortening that first run by one; it starts in a run1 and retains all old gap lengths. In bit notation the right word is 11V, where V is the unchanged old suffix after the first two ones. All common A1 paths in gap-run.md are valid without the earlier restriction that every right separation is one zero: they inspect at most the initial two ones, and attach their new runs to Q with a single-zero separation. The old gap lengths inside Q are untouched.

In the far-to-near reversed scan tail, store each run length together with its separation from the next farther run (far sentinel separation 0). The current first run's separation D is stored separately. Appending Q means appending run1 with its old separation D; new prefix runs then specify their own separation, and the new D is set by the displayed word. This is the representation used by [section-defect.js](section-defect.js).

## Exact F scan for 0LC

Start with g=1. A1/C0/D1 takes three steps to F with right word b0101V. If b=1 it is F1. On gap2 the F0/C0/D1 path consumes that gap and returns F, prepending 010 after the scanned bit. Thus after k consecutive gap2 symbols, F has right word b(010)^(k+1)1V, at cost 3+3k. If t=0 it halts there. Otherwise:

- t=1: F0/C1/E0 consumes t, exits to A0 with right 01(010)^(k+1)1V. No other left modification; three further steps. The first run1 is followed by a single-zero gap, then k+1 runs1 separated internally by two zeros, and the final one attaches to Q by a single zero.
- t>=4 or absent: F0/C0/D0/E0 takes four further steps and gives right x1010(010)^(k+1)1V. Here x=1 iff t=4 (pop it), otherwise x=0 and reduce t by 5 (absence unchanged). The first run x+1 is followed by a single-zero gap, then k+2 runs1 separated internally by two zeros, the final one attaching to Q by one zero.
- t=3: F0/C0/D0/E1 consumes t in four further steps and enters B with right b00T, where T=10(010)^(k+1)1V. Its first run1 has a double-zero separation from the next. Apply the general B-scan lemma of [section-1LC.md](section-1LC.md), which requires only that T begin in 1. Its derivation does not assume anything about later separators. In the B1 exit with j=0 the first run1 of T merges into run2; all its old separations remain. The other exits prepend ordinary alternating runs as stated there.

Every continuing A1 has first run2, first separation1; every A0 exit here has first separation1. All F and B loops consume finite left gap symbols. Costs include the initial 3+3k and the specified exit/loop costs.

## Exact F scan for 0LE

After the same three steps to F, right b0101V:
- t=0: F1.
- t>=2 or absent: F0/E0 takes two further steps and gives A with right x100101V = x1 00 1 0 1V. If t=2 then x=1, pop t, continue the left scan with first run2, first separation2. If t>=3 or absent then x=0 and reduce t by 3. This A0 has first run1, separation2, second run1. Its exact six-step path A0/B1/B0/C0/D0/E0 returns A1 with first run2 followed by run2 and then Q, both new separations1; left unchanged. **Absorb this path into the left scan**, for a total of 11 steps from the initial g=1. Even if the decreased t is 0 or 1, the next iteration handles that new gap exactly. The initial g=1 was consumed, so this normalized continuation strictly decreases the length of the finite left list.
- t=1: F0/E1 consumes t and enters B after two further steps, with right b000101V. Put T=0Kbits, Kbits=101V, whose first run1 attaches to Q by a single zero. The same B loop consumes each gap1 in four steps and prepends 10 to T. For j loops the B0 terminal word is x1010(10)^j 0Kbits (four steps), and the B1 terminal word is x101(10)^j 0Kbits (five steps). The left updates and mode x are the same as in the B-scan lemma. For B0, the j+1 new runs1 before K have internal separations1 and last separation2 to K. For B1, j=0 prepends a single run1 with separation1 to K; j>=1 prepends run2 followed by j-1 runs1, with last separation2 to K. The new first separation is1 in all cases.

Thus the only A0 with first run1 and first separation2 is absorbed by the normalized continuation above. The left scan can exit with first separation2 only on common g=0, from an A1 whose first run is 2. At every remaining scan iteration the first run is 2, all separations are 1 or 2, and all old right suffix bits beyond the first two original ones remain untouched. Termination follows from strictly decreasing finite left list length, including the normalized 0LE continuation.

## General rightward decoder

The following laws use a current first run a, a second run b, separation D between them, and separation e between b and any next run c. They count chronological left gap pushes (reverse these to prepend to the final left list).

For D=1, the original A0 laws remain valid until the pair a,b has been consumed:
- b=1: push a+1, cost a+4.
- b>=2: push a-1, then b-2 zeros, then 2, cost a+9b-5.

The only change is the remainder: if no next run, set first run1 and finish; if e=1, take c as the new first run c+1; if e=2, create first run1 with separation1 to c (do not consume c yet). This is because E0 writes the first separator zero after b, merging with c exactly when e=1.

For D=2 and a>=2, the A0/B scan reaches the second separator zero and takes C0/D0/E0. It pushes a-2 in a+5 steps, leaving first run1 with separation1 to b+1. Consume that pair with the ordinary rule. Together the chronological pushes are a-2, b zeros, 2, and the total cost is a+9b+10. The remainder is the same as above. If D=2 and a=1, the initial A0 instead returns A1 in six steps, first run2, separation1 to b+1 (the special 0LE normalization). This cannot occur during the rightward decoder: the scan exits either D=1 or a=2, and after consuming a pair, a new a=1 only has separation1 (the e=2 synthetic run, or terminal no next run). The first case's internal b>=2 reductions also have separation1.

Each pair consumes at least one original right run; the finite right decoder therefore terminates without an intervening A1. The single-run terminal path is unchanged: a=1 returns canonical in six steps with no pushes; a>=2 pushes a-2 and 2, costing a+16. The far original run1 always has a single-zero separation from its nearer neighbor; its treatment is exactly one of the two cases in the next section. Consequently this is a full exact canonical return or F1 query, not merely a bounded simulation.

The executable batches homogeneous right runs: with a=2 and D=1, each pair of (run1,separation1) tokens contributes a gap3 at cost6; with a=1,D=1, each (run1,separation2) contributes gap2 at cost5 and leaves the same a,D; with a=3,D=1, each pair of (run2,separation1) contributes two gap2 at cost16. These are repeated exact pair laws, not approximations.

## Nested acceleration survives the double gaps

The scan never changes the original tail after the first two right ones, and the new runs are attached to the original far-end run1 through a single-zero separation. Inserting a common prefix 3^n in the left input replaces the far-end run1 by 2n+1 runs1, all separated by one zero. The entire subsequent scan and the rightward pair processing up to the far-end boundary are unchanged. The old far run1 is either:
1. consumed as the final second run b=1, with D=1 and a>=2 (the latter follows because the far run's nearer separation is1, and the no-appends exit has a=2). Its final push a+1>=3 classifies the output odd; each extra two runs1 inserts one leading gap3 at cost6;
2. taken as a final first run a=2, giving final reversed pushes 20 and classifying the output even; each extra two runs1 inserts one gap3 just after 20 at cost6.

Including the scan cost4 per leading 3 gives the same first prefix substitution as nested-odd.md. The common 200 scan instead replaces the far run1 by runs (2,1,1) in near-to-far order. If the old far run was consumed as b=1, its replacement b=2 changes the old final push x=a+1 into reversed [2,x-2], with cost increase9; the two remaining run1s insert leading3 at cost6. If it was the final first run a=2, it becomes a=3 and consumes b=1 at cost7, inserting gap4 immediately after 20. Adding the 200 scan cost9 gives the same second prefix substitution. Halt surcharges are unchanged because the decoder has not yet started. Thus all three wrapper outcomes, their primitive costs, and the iterated five-return identity transfer to these two literal machines.

## Conditional identification of H281 and H182

At a left scan encounter g=1,t=3, F0=1LA exits A0 in four steps with left 1U and right run list [1,1,Q]. Its first right pair consumes five more steps, pushes gap2, and leaves A0 with left 21U and the same old right remainder (first run of Q increased by one).

For F0=0LE, its five-step path and six-step normalization give A1 with left 0U and right runs [2,2,Q]; common g=0 takes three steps to A0 with left U, then the first pair consumes fifteen steps and pushes chronological gaps1,2. The endpoint is the identical A0 with left 21U and the same right remainder. Costs 29 versus 9. Therefore whenever all encountered F0 gates have t=3, both literal machines share exact canonical trajectories, with 20 extra successful primitive moves per gate for 0LE. This is conditional; an all-time exclusion of other gate gaps would be needed for unconditional nonhalting transfer.

## Finite evidence

24,000 generated arbitrary canonical configurations (12,000 per literal, including initial F and repeated-gap2 stress cases) matched the independent primitive interpreter in endpoint, cost and F0 gap histogram. 6,400 generated wrapper instances checked all three outcomes against direct canonical steps; 10,000 root returns agreed between direct and nested replay in both variants.

At 10^18 canonical returns from C(202):

| F0 | Successful primitive transitions including seed | F0 gap3 encounters | Even outputs | Direct calls | Depth |
|---|---:|---:|---:|---:|---:|
| 0LC | 1253589578847935185254966124623166636 | 29 | 138 | 28544 | 24 |
| 0LE | 1298208760894903854228446955707711528 | 24 | 120 | 21501 | 24 |

All F0 encounters in these finite intervals had t=3; the second cost is precisely the 1LA cost plus 24*20. Neither halted within the finite horizon. No global exclusion or Lean-accepted proof is claimed.
