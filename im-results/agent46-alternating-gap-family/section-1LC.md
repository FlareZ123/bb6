# Exact canonical return for H197, F0=1LC

**Scope:** the literal table `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` from the November 29 roster. This extends the six-variant exact canonical section to a seventh distinct holdout. Blank nonhalting is not proved.

Use the gap/run encoding and C(G) from [gap-run.md](gap-run.md) and [section.md](section.md). All common local rules remain valid with positive right run lengths, not merely lengths 1 or 2. In the left scan, the first run is 2 throughout; the subsequent runs belong to {1,2,3}. The first six variants' rules apply unchanged except at g=1. The right decoder below handles the enlarged alphabet.

## General B-scan lemma

Let B scan the word b00T, where b is the scanned bit, T begins with 1, and its right run list is K. The left tail is given by the gaps including the scanned b. The B0/C0/D0/E1 loop consumes one gap1 in four steps, and changes b00T into b'00(10)T. After j such loops:
- B0 exit: next gap u>=2 or absent; four further moves give A with right x1010(10)^j T. The new mode x=1 iff u=2 (pop it), otherwise x=0 and reduce u by 3. The run list is (x+1):1^(j+1):K.
- B1 exit: next gap0 is consumed; five further moves give A with right x101(10)^j T. The new mode x=1 iff the next gap is 0 (pop it), otherwise x=0 and reduce that gap by 1. If j=0 the run list is (x+1):(K0+1):Ktail; if j>=1 it is (x+1):2:1^(j-1):K.

The bit strings follow by stepping the four- and five-transition paths. Each loop decreases the finite left gap list, so termination is unconditional.

## F-scan lemma

Start at A1 with g=1, right word 11V. After A1/C0/D1 (three steps) state F scans the next gap t. Its right word is

    b 010 1V

where b is the scanned bit. If b=1 it is F1 (halt). On gap2 the F0/C0/D1 path consumes that gap and returns to F, prepending 011 to the tail following the scanned bit. Thus after consuming k consecutive gap2 symbols, in 3+3k total steps, F scans the next gap t, right word

    b (011)^k 010 1V.

The remaining cases are exhaustive:
- **t=0:** F1 query, cost 3+3k.
- **t>=4 or absent:** F0/C0/D0/E0 (four steps) gives A with right x1011(011)^k0101V. The new mode x=1 iff t=4 (pop it); otherwise x=0, decrease t by 5 (absence unchanged). Relative to the old first run 2 and its tail, the new right run list is (x+1):2^(k+1):1:Q, where Q=1:oldTail. Therefore append 11 followed by 2^(k+1) to the reversed scan tail.
- **t=3:** F0/C0/D0/E1 (four steps) consumes t and enters B, with right b00T and K=2^(k+1):1:Q. Apply the B-scan lemma. If j=0 and B1 exits, the first run of K is increased from 2 to 3; this is the only source of length-3 runs in the left scan. Otherwise use the unmerged K.
- **t=1:** F0/C1/E1 (three steps) consumes t and enters B on a known zero with right 000T and K=2^k:1:Q. Let u be the next left gap. If u>=1 or absent, the B0 terminal path takes four steps and gives (x+1):1:K; x=1 iff u=1 (pop it), otherwise x=0 and decrease u by 2. If u=0, the first B loop is forced (four steps), consuming u and changing T to 10T. Continue the B-scan lemma with one already completed loop (so its exponent j is the remaining number of gap1 loops plus 1). The extra four steps are charged once.

For x=1 each case appends a finite tail and returns to the left sweep with first right run 2. For x=0 it exits that sweep with first right run 1. The left gap list strictly decreases on each continuation (each consumes at least the initial g=1). A right run of length3 can only be appended once per F scan in the indicated B1 merge; the next continuation always appends at least one 1 to the reversed tail, so length3 runs cannot be adjacent in that representation. No new F query can occur in the rightward sweep.

## Extended right decoder

The A0 rules of gap-run.md are derived for arbitrary positive lengths a,b. When b>=2, repeat the A0 reduction b-1 times before the final b=1 consumption: the left gaps pushed, in chronological order, are a-1, then b-2 copies of 0, then 2. The total cost is

    (a+8)+9(b-2)+5 = a+9b-5.

The resulting first run of the remaining right list is c+1 if it exists, otherwise the terminal [1]. Reverse the pushed gaps to get [2,0^(b-2),a-1]. The existing b=1 rule is unchanged. Hence in the decoder a pair of run lengths b,c emits [c+2] at cost c+5 for b=1, or [2,0^(b-2),c] at cost c+9b-4 for b>=2. The final singleton b emits [a+1] at cost a+4 for b=1, or [2,0^(b-2),a-1] at cost a+9b-5. The initial even-parity emission and costs are unchanged (the farthest initial run remains 1). This proves the exact arbitrary-natural-gap canonical section, including all additional F1 opportunities inside the F scan.

## Computation and nested reuse

[section-1LC.js](section-1LC.js) implements the proof with BigInt run counts and exact primitive costs; the independent literal-machine simulator in that file tests the next canonical return or undefined instruction. 12,000 generated configurations (half with an explicit initial g=1 and up to five consecutive gap2 symbols) agreed in endpoint, cost and F0 gap histogram. The tests include arbitrary gaps, not just authentic roots. The proof, not sampling, establishes the recurrence.

The prefix substitutions in [nested-odd.md](nested-odd.md) remain valid: the original far-end symbol is 1, and replacing the pending 1 by 2 changes [c+2] to [2,c], at extra cost 9 for every c>=1. Thus the same nested five-return acceleration applies without alteration, except the gate histogram now includes each F0 encounter rather than only the last gate per section.

The accelerated and direct canonical executions agree on the first 10,000 root returns: 126095616 successful primitive steps including the seed, two F0 encounters with gap3, 16 even outputs. At 10^18 returns, the exact finite result is:

- 1747396933847407475041657032845196908 successful primitive transitions;
- 27 F0 encounters, all at gap3; 128 even outputs;
- 24594 direct canonical step calls and recursion depth 24, 90 final run blocks.

No root halt is observed in this interval. No Lean compilation or global upper-bound change is claimed. The next task is the all-time gate/defect invariant, which now covers seven machines instead of six.
