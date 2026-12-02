# Complete counted gap/run reduction for six holdouts

This strengthens the section identities in README.md to a closed, exact blank-root recurrence for H043 (1RA), H089 (0RB), H182 (1LA), H188 (0RE), H461 (1LB), H495 (0RA). These suffixes denote F0 of the common literal family. **None is decided here.** The point is to remove all primitive-state and tape-search ambiguity, including the formerly open 001 left scan, while proving a finite alphabet for the right half.

## Encoding and exact criterion

At an A configuration encode the left half, nearest first, by gap list G=[g0,g1,...], where g is the number of zeros before the next 1. Empty G means all remaining bits are zero. Encode the right half by a mode m (the scanned bit) and the nonempty list R=[a,b,...] of lengths of consecutive one-runs separated by a single 0. For m=0 there is one initial zero before the first run; for m=1 the first run begins at the head. All trailing blanks are implicit. At the 32-successful-step blank entry the encoding is (1,[2,0,2],[2,1]).

The right invariant is: a∈{1,2,3}, every later run is 1 or 2, and a≥2 when m=1. The left gaps are arbitrary natural numbers; no boundedness hypothesis. The following recurrence maps one A configuration to a later A configuration without any hidden undefined instruction, or to the unique F1 query. It preserves the right invariant. Hence for each of the six literal machines, blank halting is **equivalent** to reaching m=1, G=1:0:G' from that initial triple, with the primitive successful-step count obtained by adding the displayed costs plus 32 and then 3 at the halt query. Under the convention counting the halt step itself, add one further step.

Use ':' for cons, ++ for concatenation, empty list [], and ∞ for an absent first gap. Consuming any finite number of zeros from an empty left list leaves it empty. A right list suffix denoted W is untouched. All updates are on nearest-first left and right lists.

## A0 rules

| Right before | Left update | Right after | m | cost | head displacement |
|---|---|---|---:|---:|---:|
| [1] | unchanged | [2,1] | 1 | 6 | 0 |
| [a], a≥2 | push a−2 | [1,1] | 0 | a+5 | a−1 |
| a:1:[] | push a+1 | [1] | 0 | a+4 | a+2 |
| a:1:c:W | push a+1 | (c+1):W | 0 | a+4 | a+2 |
| a:b:W, b≥2 | push a−1 | 1:(b−1):W | 0 | a+8 | a |

Proof: A0 writes1 and enters B; B clears the first a ones, then the separating 0 and enters C. If C scans a 1, E sees the next bit. E0 returns A directly; E1 clears and returns B, which sees the two just-cleared cells, and the next C0/D0/E0 return A. If C instead scans a trailing 0 after the only run, C0/D0/E0 return A (the a=1 case puts the head on the initial written1). All visited symbols and costs follow in these cases. No D1 can occur because D reached from C0 scans the just-cleared B0 cell.

## A1 rules except g=1

Write R=a:W, a≥2; set Q=(a−1):W.
- g=0: pop g; m=0, R unchanged; cost3, displacement −1.
- g=3: pop g; m=1, R=2:1:Q; cost4, displacement −4.
- g≥4 or ∞: reduce g by4 (or leave empty), m=0, R=1:1:Q; cost4, displacement −4.
- g=2: pop g; enter B after4 transitions. Remove the maximal prefix of k copies of gap1 from remaining G, and put Q'=1^k ++ Q. If next gap t=0, pop it; look at next gap u. If u=0, pop it and set m=1; otherwise decrease u by1 and set m=0. R=(m+1):2:Q', cost9+4k, displacement −5−2k.
- g=2 and next gap after those k ones is t≥2 or ∞: if t=2, pop it and set m=1; otherwise reduce t by3 (or leave empty) and set m=0. R=(m+1):1:1:Q', cost8+4k, displacement −6−2k.

Proof of the unbounded branch: from A1 and left prefix 001, A1/C0/D0/E1 give B on the next left cell, with right word b00(10)U where b is the new scanned bit and U is original right word after its first 1. Each B0/C0/D0/E1 loop consumes one left gap1 and adds one alternating pair, retaining B with right word b00(10)^(k+1)U. If B1, B1/B0/C0/D0/E0 finish in five moves. If B0 and the next-left bit is0, B0/C0/D0/E0 finish in four. These cases are exhaustive and the scan terminates because the finite list cannot contain infinitely many gap1 symbols. Since the original a≥2, U begins1 and these strings have no double zero at the next A; the run-list formulas are obtained by merging that last 1 with the remaining a−2 ones. In the B1 exit the exact right string is x1011(01)^(k+1)V; in the B0 exit it is x1(01)^(k+3)V, where original right is 11V and x is the new scanned bit.

## A1 with g=1: the only halt gate

Pop g=1 and write t for the next left gap (∞ if empty). A1/C0/D1 gives F on the first bit beyond the second left 1. If t=0 this bit is1, the unique halt. Otherwise t≥1 and the following F0 rule applies. All costs include the first three moves to F0.

| F0 | Condition | Left update after popping g | Mode | Right | cost | displacement |
|---|---|---|---:|---|---:|---:|
| 0RB | t≥1 | increase t by1 | 0 | R | 7 | −1 |
| 0RE | t≥1 | decrease t by1 | 0 | 2:Q | 5 | −3 |
| 1LB | t≥2 or ∞ | decrease t by1 | 0 | 2:Q | 7 | −3 |
| 1LB | t=1 | pop t, increase next gap by3 | 0 | R | 9 | −1 |
| 1LA | t=1 | pop t | 1 | 2:1:Q | 4 | −4 |
| 1LA | t≥2 or ∞ | decrease t by2 | 0 | 1:1:Q | 4 | −4 |
| 1RA | t≥1 | decrease t by1, push0 | 0 | 1:Q | 4 | −2 |
| 0RA | t≥1 | unchanged | 0 | 1:Q | 4 | −2 |

These are literal finite paths: after F0, 0RB uses B0/C1/E0; 0RE uses E0; 1LB uses B0/C1/E0 if t≥2, and B1/B1/B0/C1/E0 if t=1. F0=1LA,1RA,0RA directly reach A. The 1LB vs 0RE local merge is exact whenever t≥2, with two extra successful steps for 1LB. The H188/H461 trajectories therefore coincide up to any first A1 gate with t=1; proving avoidance of that gate would establish an unconditional transfer. This is not assumed.

## Induction and scope

Each right update preserves the stated domain because a−1∈{1,2}, and c+1≤3 occurs only as the first run. All left updates preserve natural gaps or the empty convention. The initial encoding satisfies the domain. Every transition either gives the next A configuration after finitely many positive primitive moves, or reaches F1; conversely no other undefined instruction exists. This proves the exact equivalence without relying on a finite sample. The other three F0 variants 0LC,1LC,0LE are excluded from this complete recurrence because they can introduce consecutive-zero defects or new F queries. They retain the common sweep results.

Executable recurrence: gap-run.js. Independent direct interpreter compared every macro endpoint, head displacement, cost, and domain for ~1 million primitive transitions per variant, including their first F0 resets. All six matched. The proof is at paper/local-step level; no Lean certificate or universal exclusion of the halt gate claimed.
