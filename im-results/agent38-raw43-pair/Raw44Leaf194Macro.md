# Raw44 B1=0LB leaf 194: exact B0 return system
Status: exact paper-level reduction, **not yet a nonhalting certificate or a Cover**.

Literal partial table: `1RB0RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1RD1RB`. E0 is the sole hole. Starting from the blank tape, A0 takes one step to B reading zero, with left word 1 and empty right word.

Represent the tape at B0 as (L,R), both words nearest first, with the scanned zero omitted and implicit infinitely many trailing zeros. In the following table beta is an arbitrary right tail. The left tail gamma and the leading-one run length ell are used in the 00 case only, where L=1^ell 0 gamma. Every right word matches precisely one row.

| R | new L | new R | defined steps to next B0 |
|---|---|---|---:|
| 00 beta | gamma | 0^ell 111 beta | 5+ell |
| 01 beta | 1 L | 1 beta | 3 |
| 10 beta | E0 queried | — | 2 to E0 |
| 1100 beta | 1101 L | beta | 4 |
| 1101 beta | 1 L | 000 beta | 7 |
| 11110 beta | 10101 L | beta | 5 |
| 11111 beta | 101 L | 00 beta | 7 |
| 11100 beta | 101 L | 11 beta | 7 |
| 11101 beta | 101 L | 01 beta | 7 |

Derivation: B0 and C0/C1 initiate every row; C0 dispatches to D, C1 to E. In the 00 case D0 writes at offsets +2,+1 and D1 at 0 returns to the left; B1 erases exactly ell ones until the first zero. In the 01 case D1 returns directly to B0. The 10 case dispatches directly to the hole E0. For the other rows E1 writes one, A0 or A1 dispatches to B or F; F0/F1 dispatches to D or B. Substitution of those instructions and, when needed, the B1 erasures gives the finite table. No other hole is used, and the head reads zero at the next B return. The costs count actual defined transitions, not macro calls.

The left word is always a sequence of positive one-run lengths separated by a single zero (with blank tail). This follows by induction: each push begins and ends with 1 and has isolated internal zeros; the drain removes the first run and its separator. Thus store the left as a list of positive integers. Push 1 increments its first entry (or creates 1); the pushes 1101, 10101 and 101 additionally prepend [2], [1,1] and [1] respectively. Drain pops the first entry, or uses ell=0 on the empty list.

## Exact secondary simplification
When R begins with a leading one-run of length n>=5, the sequence 11111,00,01 occurs consecutively: the first pushes a new left run of length 1; the second pops precisely that run; the third increments the exposed run. Combined, this subtracts two from n, increments the old first left run twice (or creates 2), and leaves the farther right tail unchanged. Cost: 7+6+3=16. This can be iterated until the leading one-run is length 3 or 4. Likewise, 11101 followed by 01 replaces the leading triple and separator by the next one-run, and prepends [2] after incrementing the old left run; cost 10.

## Reproduction and limitations
Run `node im-results/agent38-raw43-pair/leaf194_macro.cjs 2000000`. The independent primitive simulator was compared with the formula on all 32,768 pairs of length-7 left and length-8 right bitstrings (blank padded); all matched including exact costs and the hazard. This finite check supports the derivation but is not the infinite-orbit argument.

On two million macro calls from the blank seed the maximal observed left run length was 22, maximal left stack depth 1353; sampled right finite gaps and one-runs were at most 18. These are observations only, not global bounds. The unresolved objective is an inductive invariant excluding right prefix 10 on the authentic orbit. Right-only abstraction that chooses the drained length freely is unsound for this purpose: it admits spurious forbidden-prefix paths. The coupling of both sides must be retained. No raw proof, canonical decrement or BB(6) value follows yet.
