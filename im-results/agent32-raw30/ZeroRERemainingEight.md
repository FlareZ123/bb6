# ZeroRE: remaining eight children, exact candidate discovery

Discovery source 3ed63415ce9fa9d70a6c590b7760bb946319f0c6, run [46865799811](https://github.com/FlareZ123/bb6/actions/runs/46865799811), all eight jobs successful. Imported candidate JSON under [discovery-46865799811](discovery-46865799811/). These are **untrusted search outputs**, not accepted Covers; the original Lean semantics must check the final partitions.

| E0 | nodes | open | NGram | run | hard | late | block | late multi-hole | unresolved |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1LC | 392761 | 12438 | 12077 | 350 | 11 | 4 | 7 | 0 | 0 |
| 1LD | 1173961 | 50911 | 47946 | 2644 | 321 | 156 | 140 | 6 | 25 |
| 1RD | 719593 | 28835 | 27231 | 1511 | 93 | 39 | 45 | 0 | 9 |
| 0LE | 430249 | 7648 | 7154 | 488 | 6 | 0 | 5 | 0 | 1 |
| 1LE | 822433 | 23427 | 21738 | 1638 | 51 | 18 | 29 | 0 | 4 |
| 0RF | 304273 | 10279 | 9855 | 405 | 19 | 8 | 11 | 0 | 0 |
| 1LF | 1320721 | 61162 | 59095 | 1900 | 167 | 69 | 82 | 1 | 16 |
| 1RF | 567025 | 27035 | 26024 | 939 | 72 | 37 | 32 | 0 | 3 |

1LC and 0RF have all candidate witnesses; original-source builds 46866955674 and corrected 46867553764. Initial 0RF 46866965112 failed due to a missing routing clause; repaired in e0ddac3d412fa8f7a0c43e57694a4f61792f124c.

0LE's sole unresolved leaf is `1RB---1RC0LD0RD0RE1LB0LB0LE1RF1RD1RA`. At step 2219 the nearest-first zipper is A, L=01101111, R=P++T where P=000000000000000000000000000000000000100000, T=0010010001001. An exact 2084-step segment gives A, L unchanged, R=P++W++T where W=00100000000000000000000000000000010001. The same segment works for every arbitrary suffix R in place of T, moving the head 38 cells left; the maximum rightward excursion is 42 cells from the starting head. Therefore P++W^n++T is a positive-cost pump. Candidate proof Raw30ZeroREZeroLEPump.lean (source f6f9556cb19b2b54f71f0008810785f3dbbcb65a), focused check 46867535307, complete child assembly 46867543566, both pending at 11:06. All six hard leaf candidates now accounted for if the proof passes.

## Additional late first queries

A direct simulator of all 57 unresolved leaves other than 0LE, up to 10,000,000 transitions, found eight first-query candidates:
| E0 | JSON row | first query | table |
|---|---:|---:|---|
| 1LD | 84 | 25454 | `1RB1RD1RC0LB0RD0RE1LB0LF1LD1RA---0RD` |
| 1LD | 90 | 25388 | `1RB1RD1RC0LB0RD0RE1LB1LF1LD1RA---1RC` |
| 1LD | 130 | 25321 | `1RB1RF1RC0LB0RD0RE1LB---1LD1RA1LB0RE` |
| 1LD | 137 | 58462 | `1RB1RA1RC0LB0RD0RE1LB1RF1LD1RC---0RA` |
| 1LF | 22 | 111310 | `1RB0LF1RC---0RD0RE1LB1RC1LF1RB0LA0LC` |
| 1LF | 75 | 40816 | `1RB---1RC0LE0RD0RE1LB0RB1LF0RE0LB0LA` |
| 1LF | 76 | 321813 | `1RB---1RC0LE0RD0RE1LB0RB1LF0RE0LB1LA` |
| 1LF | 106 | 25321 | `1RB1RF1RC0LB0RD0RE1LB---1LF1RA1LB0RE` |

This lowers the unresolved list to 49 (plus the 0LE pump pending). The 1LD and 1LF multi-hole late leaves still require exact child expansion; do not turn a late multi-hole query into a close. Seven slow narrow-span candidates were additionally checked to 20M transitions, with no exact repeat at 256-step checkpoints; this is not evidence of nonhalting. Focus next on the shared 1LD/1LE E0-equivalent growth group (1LD indices 158,159,170,173,190; 1LE 45,47,48,49), then the other unresolved groups. No global decrement claimed.

## Row 90 of 1RD: mathematical nonhalting proof

[Unbounded nested packet recurrence](ZeroREOneRD90.md) gives a new all-time paper proof for row 90, using strong induction on the number of right packets. [Literal checker](ZeroREOneRD90.js) checks the finite local identities. Lean source accepted in run 47014839093, commit e35b8157299e9d4f87949c66c158625117a7d8f8. Child integration pending; do not count a global decrement.

## Row 74 of 1RD: kernel-accepted closed tape language

[Two-token invariant](ZeroREOneRD74.md), Lean theorem `BB6.Agent32Raw30ZeroREOneRD74.never`, source bf26ba7b3b0749d59946bed75277b6b92c4db9e2, run 47016366895, standard axioms only. Seven of the original nine hard 1RD candidates remain without individual proofs in this invocation (other prior work may reduce this). No global decrement.


## Rows 45 and 17 of 1RD: new unbounded proofs

Row 45: [packet grammar closure](ZeroREOneRD45.md), [opaque-tail kernels](ZeroREOneRD45.js), original Lean theorem `BB6.Agent32Raw30ZeroREOneRD45.never` in [core](Raw30ZeroREOneRD45Core.lean) and [grammar](Raw30ZeroREOneRD45.lean). Focused build [47036803050](https://github.com/FlareZ123/bb6/actions/runs/47036803050), source bc6048e85f77aab68695c269724a91293b9450f2, artifact 15685549245 (ZIP SHA-256 ddc61435f307e397d5b8d2a39fd27cff36499c9045c4596ecb9bb943bc0e450b), success with no sorryAx/native_decide. The invariant is a stack of 6-modular unary packets paired with a normal/special right language; all compatible completions are nonhalting.

Row 17: [parity and odd-gap invariant](ZeroREOneRD17.md), [literal kernels](ZeroREOneRD17.js), [Lean source](Raw30ZeroREOneRD17.lean). Focused build [47037758327](https://github.com/FlareZ123/bb6/actions/runs/47037758327) succeeded at source f949c5c8ee8c3cb20ac2e82ebea2f9eb39ed4b80; artifact 15687705076 (ZIP SHA-256 c76aa0a16d5236f2e7494c5ed177244481eadf8069e4957203c38b3a5a7c5e0a), standard axioms only. The left parity and terminal-run shape jointly exclude the exceptional solid-left length-three right gap. The exact 1RD unresolved literal list is now 31,33,37,77,79. Parent integration remains pending; no global decrement.

## Row 37: exact five-phase packet growth

[Paper proof](ZeroREOneRD37.md), [literal kernel checker](ZeroREOneRD37.js), [Lean source](Raw30ZeroREOneRD37.lean). Focused build [47050612400](https://github.com/FlareZ123/bb6/actions/runs/47050612400) succeeded at source 39fd74eb975f82bae5547d391e85cf6b6a8bc79e. The exact all-time recurrence is C(n,U14) -> C(n+5,U14) in 230n+1294 moves, with blank seed n=5 at 1586. The four unresolved hard rows are 31,33,77,79; parent integration remains pending.

## Rows 79 and 77: two additional accepted all-time nonhalting proofs

- Row 79: [marked-token packet invariant](ZeroREOneRD79.md), [core](Raw30ZeroREOneRD79Core.lean), [closure](Raw30ZeroREOneRD79.lean). Focused build [47054531046](https://github.com/FlareZ123/bb6/actions/runs/47054531046), source 9a4cca5edb6269000a5bd9fe64baa9ef2e0dedf5, success. Arbitrary unary packets and a distinguished separator; positive returns preserve the invariant.
- Row 77: [fixed-block growth](ZeroREOneRD77.md), [Lean source](Raw30ZeroREOneRD77.lean). Focused build [47054895171](https://github.com/FlareZ123/bb6/actions/runs/47054895171), source d24340b6ed5c98b9eb651d0f38a1d7721ba47fc2, success. Blank seed 27745, arbitrary-tail pump 16070, block 110 cells.

The 93 hard rows now partition as 7 accepted manual nonhalters, 45 block candidates, 39 single-hole late-query candidates, and 2 unresolved literals (31,33). No complete 1RD Cover or parent decrement yet.


## 2026-12-03 — twelve additional original-source nonhalting theorems

All nine manual 1RD proofs now pass Lean (31/33: run 47062866234). Full 1RD cut at source 05150f75121925272521c7300c6686ba89a925a5 prepared in run 47063595126, resumed 47093945083 and 47096230680, then 47100807588. 35 of 48 initially complete; 2 more complete in the last resume, 11 remaining. Checkpoint artifacts persist. No full Cover yet.

| Exact discovery row(s) | Method | Accepted Lean run |
|---|---|---|
| 1LF 15,20,127; 1LD 240,251,271 | [Arbitrary-tail fixed pumps](ZeroREAdditionalPumps.md) | [47097143501](https://github.com/FlareZ123/bb6/actions/runs/47097143501), source 1c3b4fc0dca440b3b78f8a7277c88ea76de0d1b2 |
| 1LF 52,53 | [Paired-word invariant](ZeroREOneLF52_53.md) | [47097152144](https://github.com/FlareZ123/bb6/actions/runs/47097152144), same source |
| 1LF 59 | [Triple-packet invariant](ZeroREOneLF59.md) | [47097990065](https://github.com/FlareZ123/bb6/actions/runs/47097990065), source 1c10ab35a805dd8eccb43fbab892c9026d804c02 |
| 1LD 8; 1LF 41,42 | [Shared six-phase packet-gap invariant](ZeroREPacketGap.md) | [47100962801](https://github.com/FlareZ123/bb6/actions/runs/47100962801), source 88f966d64d20171c7774b55a20b20e71f28719be |

All twelve pass original-source Lean, with no sorryAx/native_decide. Eleven single-hole cylinders and one two-hole cylinder, total 900 literal completions of distinct discovery rows. These are local cut leaves, not 900 new canonical representatives. 1LF unresolved nonhalting-vs-late rows are now only 34 and 124, conditional on earlier 65/67 proofs and exact late query replay for 22,75,76,106; the earlier two-hole late row 91 must be expanded. Parent Cover remains open. Do not rediscover the listed twelve rows or confuse the local cylinder count with the global roster.

### LF91 exact two-hole expansion — accepted 2026-12-03

The four one-hole descendants D1=1LC, 0RD, 0LD, 0LF are kernel-accepted via [run 47103701246](https://github.com/FlareZ123/bb6/actions/runs/47103701246), source 85f08060cfba53386dd0d9ea1be3d1f6a8ba90d0. See [derivation](ZeroREOneLF91.md) and [Lean source](Raw30ZeroRELF91.lean). This adds 100 literal completions, for 1,000 across this invocation's 16 disjoint local proof cylinders. LF91 still has sixteen unresolved D1 descendants and four late F1 query descendants, plus the immediate halt choice. No parent Cover or global canonical decrement is claimed.

## 2026-12-03 — eight newly accepted 1LD cylinders

[Periodic sweep dossier](LDPeriodicSweep.md) (rows 17,135,217,222,238,290,313) and [three-counter dossier](LD243Counter.md) (243) give original-source accepted nonhalters, 200 local completions. See the [mathematical result](../../results/2026-12-03-raw30-ld-affine-and-three-counter-agent32.md). Prior accepted binary family 46946037276 already covers LD158/159/170/173/190 and LE45/47/48/49; do not recount or repeat. Prior LD8/57/240/251/271 already accepted. LD84/90/130/137 are late queries, not nonhalting certificates; exact late child expansion remains needed where multi-hole. Of the original 25 difficult LD discovery rows, only 50,280,284 lack accepted nonhalting/late classifications. [Shared odd-packet proof candidate](LD280Packet.md) constructs complete mathematical witness paths for 280 and 284, pending independent Lean composition. Row 50 remains the unsolved dynamical problem. Parent integration and global decrement remain open.

## 2026-12-03 — all original 1LD dynamical discovery leaves classified

[LD50 recursive-return theorem](LD50RecursiveReturn.md), run 47176379191, and [LD280/284 packet transducer theorems](LD280Packet.md), run 47177584443, now pass original Lean. Of the 25 formerly unresolved discovery rows, 21 have accepted nonhalting proofs and four are late single-hole first-query candidates. The 321 hard rows thus partition as 21 accepted nonhalting cylinders, 160 single-hole late-query candidates, 140 block candidates and six late multi-hole rows. Correctness still requires source-connected checking of the late/block witnesses, recursive expansion of the six multi-hole rows, and full 1LD Cover integration. No global decrement.
