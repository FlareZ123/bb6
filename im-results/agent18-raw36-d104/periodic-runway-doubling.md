# D104 holdout: periodic runway and doubling epochs

**Status:** intermediate computational evidence only; not a nonhalting proof.

Target six-state table (undefined transition is F0):

`1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0LD`

The direct simulator in [`periodic_runway_probe.js`](periodic_runway_probe.js) uses this table from the blank tape, checks 10,000,000 transitions, verifies two local glider macros, and extracts the recurring left-boundary configurations. It is intentionally a small independent byte-tape implementation, not a reuse of the earlier RLE simulator.

## Periodic backbone

Let

[
P=011111,qquad Q=111110.
]

These are the same period viewed from opposite orientations. At 10,000,000 transitions the simulator has:

- state E (state index 4), head at coordinate 1670;
- visited interval ([-26,2140]);
- 19 cells differing from the globally anchored background (P), in clusters
  [
  [-23,-19],{-17},[-14,-12],[-10,-9],{-6},
  [1670,1671],[2136,2140].
  ]
- apart from the two-cell head defect at 1670–1671, the interval ([-5,2135]) agrees with (P). The block ([0,2135]) is exactly (P^{356}).

This is an empirical tape-shape observation at one finite time, not an invariant yet.

## Local travelling-defect identities

At the sampled A-state configuration after 9,999,761 transitions:

- the head reads 0;
- after 18 transitions it is again in A, six cells to the right;
- the 41-bit window of radius 20 around the head is identical before and after;
- the changed cells relative to the old tape are offsets (0,1,2,3,6,7,8,9).

At the sampled A-state configuration after 2,999,363 transitions:

- the head reads 1;
- after 8 transitions it is again in A, six cells to the left;
- the 31-bit window of radius 15 is identical before and after;
- the changed cells are offsets (-7,-1).

The repeated rightward A-event phases observed in the 12,308–42,574 interval have run-length signatures (runs are read outward from the head):

| Phase | Scanned bit | Left runs | Right runs | Next A event |
|---|---:|---|---|---|
| R0 | 0 | ([2,1,5,1]) | ([2,1,5,1,5]) | 9 steps, displacement (+3), R1 |
| R1 | 1 | ([1,1,3,1]) | ([2,3,1,5,1]) | 3 steps, displacement (-1), R2 |
| R2 | 0 | ([4,1,5,1]) | ([1,2,3,1,5]) | 6 steps, displacement (+4), R0 |

Thus R0–R1–R2 is an 18-step, (+6) macro. A separate leftward phase L has scanned bit 1, left runs ([6,1,5,1]), right runs ([4,1,5,1,5]), and returns to the same local signature after 8 steps with displacement (-6).

These local identities are evidence for a periodic-background defect grammar. They do not alone establish that the required periodic tail is present at every future macro application, nor do they describe the boundary turns.

## Exact observed boundary epochs

At the following times the head is at the leftmost visited cell, in E on 1. The tape from the head through the rightmost visited cell has the form

[
1^n,0,Q^b,S,
]

where the current head cell is the first 1. In the nearest-first zipper convention, the left stack is ([1]) and the right stack is (1^{n-1}0Q^bS).

| (k) | Steps | (n) | (b) | (S) |
|---:|---:|---:|---:|---|
| 0 | 542 | 8 | 0 | `111011011000` |
| 1 | 1,320 | 10 | 1 | `1111111111000` |
| 2 | 3,954 | 12 | 4 | `111011011000` |
| 3 | 12,308 | 14 | 9 | `1111111111000` |
| 4 | 42,574 | 16 | 20 | `111011011000` |
| 5 | 156,112 | 18 | 41 | `1111111111000` |
| 6 | 596,426 | 20 | 84 | `111011011000` |
| 7 | 2,328,780 | 22 | 169 | `1111111111000` |
| 8 | 9,201,606 | 24 | 340 | `111011011000` |

The observed recurrence, with (k) starting at zero, is

[
n_k=8+2k,qquad
b_0=0,qquad
b_{k+1}=2b_k+1+(kmod 2),
]
and (S_k) alternates between the two displayed suffixes.

The recurrence has the closed forms
[
b_{2m}=rac{4(4^m-1)}{3},qquad
b_{2m+1}=rac{8cdot4^m-5}{3}.
]

The nine rows are exact outputs of the byte-tape simulation. The recurrence is an observed pattern, not yet a proved all-(k) theorem.

## Formal proof target

The compact candidate epoch family is

[
E_k=leftlangle
E, [1], 1^{n_k-1},0,Q^{b_k},S_k
ightangle.
]

A proof that for every (k) there is a positive (t_k) with
[
operatorname{run0}(T,t_k,E_k)=E_{k+1}
]
would give a nonhalting certificate via the reusable `never_of_growth` theorem in `im-results/agent29-raw36/ClosedGrowth.lean`.

The likely route is a nested/correlated sweep grammar over (Q^b): the observed (b)-parameter doubles while the unary boundary run grows by two and the finite suffix toggles. The generic zipper interpreter and `sweepL`/`sweepR` lemmas are in `im-results/agent31-three-hole-tnf/SweepPumping.lean`. Related proof patterns are `im-results/agent29-raw36/Raw36B1LCDefect.lean` and `im-results/agent8-raw54/Raw54LB2415.lean`.

Do not promote this note to `results/` until the epoch recurrence and all boundary transitions are proved in Lean. In particular, the glider identities and nine observed epochs are not a substitute for a closure proof.
