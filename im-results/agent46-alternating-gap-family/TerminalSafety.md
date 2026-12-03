# First-even safety of every inner-funded non-LC clean stack

**Paper-level theorem with exhaustive regular-language terminal certificate.** Let k>=2 and let E(x)=20 3^m 4 3^x1 ... 4 3^xk 2, with arbitrary natural m. Assume x_i>=9*5^(k-i-1) for 1<=i<k and x_k>=1, i.e. every ordinary inner budget is met. No extra first-inner slack is required. For each of F0=0RA,1RA,0RE,1LB,0RB,1LA,0LE the first even return exists, no F1 occurs before it, and every F0 in this interval has gap 2 or 3. For 1LA, every gap-2 F0 is followed in the left gap list by 0. The result is a prepared-configuration theorem, not an authentic-blank-root nonhalting proof.

The other two variants are excluded from this statement: explicit minimum-slack LC halting cylinders were proved in [MinimumSlackHalts.md](MinimumSlackHalts.md). Depth k=1 is also excluded: the same note gives an infinite odd 1LA phase from E(5,1).

## Proof: reduction to small shortages

Use the notation and exact partial clocks of [OuterCollision.md](OuterCollision.md), [PostClean.md](PostClean.md), and [BorrowedCounters.md](BorrowedCounters.md). Set p=5^(k-1), s=x1-9*5^(k-2). For m>=9p the full clean clock already proves the assertion. For m<9p, the signed maximal five-block lift and its nine residue rows give the first collision 3^n 20 3^L tag 3^X W. The collision formulas are valid at s=0; it is the subsequent opaque-prefix rules that need the stated positivity guards.

The remaining stripped inner suffix W has r odd returns, then a common gate-free even return. Its remaining signed budget D=3r+1-(ell_final-ell) is strictly increasing as a deficit function of elapsed time. The last two deficit increments are both 2 (the final countdown of V2; k>=2). Thus D=1 at r=0, D=3 at r=1, and D>=5 at r>=2. Write T=(200 3*)+ 2 for the regular language of final stripped V2 tails, and W1=201 3* (200 3*)* 2 for its one-before-final tails. Both exact forms follow from the partial clock.

### The shortage lemma

Suppose a common local reduction has reached 3^N 200 3^Z W (N>=3,Z>=0), and M=Z+1. If M>=D, the existing 200 clock completes the phase. Otherwise set delta=D-M. For 1<=delta<=3 and r>=2, or delta=1 and r=1, the signed lift advances from the virtual pre-countdown 3^(N-3)20 3^M W by j2=r when delta=1 and j2=r-1 when delta=2,3. All earlier deficit values are <=M, and the final one is <=M+1; this is exactly the signed lifting hypothesis. Here j2>=1, so subtract the three countdowns already executed. Removing the resulting leading 3 run gives one of these words:

| delta | Residual word |
|---|---|
| 1 | 20 T |
| 2 | 203201 3* (200 3*)* 2 |
| 3 | 20201 3* (200 3*)* 2 |

Indeed the residual run length at the lift endpoint is M+1-D(j2), respectively 0,1,0. The terminal automaton below proves that all these words reach a first even return without a forbidden F0/F1. Leading 3 transport preserves parity and gate gaps, so removing that run is exact for this purpose.

### Exhaustive initial collision cases

For m=0,1 the existing common rows are funded or lead-clock rows since x1>=9. Otherwise let b=m mod9. For b=2,3 the local count X=D+s; for b=4..8 it is D+s-1. Thus if r>=1 the finite prefix table applies even when s=0. The only possible underfunded non-gate continuation is b=2 with s=0: its 200 clock has M=D-1, which is covered by the shortage lemma (delta=1). All other non-gate rows are immediate even or funded lead-clock cases. At r=0,s=0, b=2..8 give the following stripped initial words, respectively:

    20203 T, 203203 T, 20202 T, 203202 T,
    20201 T, 203201 T, 20200 T.

They are all included in the terminal automaton. At r=0,s>0 the original non-gate prefix guards suffice (b=2,3 have X>=2); funded 200 or lead clocks apply.

The remaining initial collisions are gates b=0,1,5. The double-200 transfer for b=0 is valid because r>=1 and X=D+s-1>=2; after one child odd step it gives a direct gate 1 3^Y W (the preceding 212 is equivalent to two leading 3 symbols for parity and output), with updated Y=D+s+1. For b=1 the gate is enclosed, 2001 3^Y W, with Y=D+s+1. For b=5 the gate is direct with Y=D+s-1; the five-return local gate prefix is valid even when X=0 and r=0, as in MinimumSlackHalts.

For r>=2 we have Y>=4 for a direct gate and Y>=6 for an enclosed gate. For r<=1,Y>6 the following reductions also have sufficient prefix counts. The four variants 0RA,1RA,0RE,1LB exit even at these gates (OuterCollision section 4). For 0RB a direct gate reduces to 200 clock budget M=Y-1, an enclosed gate to M=Y-2. For 1LA/0LE the direct budget is M=Y-2 and the enclosed gate reduces to a second direct gate with Y-1, then M=Y-3. These are precisely the explicit common normalization rows already proved in OuterCollision; in the enclosed LA/LE case the lower bound Y>=6 gives the second gate's required count. Since Y is D+s-1 or D+s+1, the shortage delta is at most 3. For r>=2 this is covered by the shortage lemma; for r<=1,Y>6 the budget is funded (D<=3).

The only remaining gate cases have r<=1,Y<=6. Their exact stripped inputs lie in the following regular families, without an upper bound on any tail count or depth:

| r | direct | enclosed |
|---|---|---|
|0|1 3^Y T, 0<=Y<=6|2001 3^Y T, 2<=Y<=6|
|1|1 3^Y W1, 2<=Y<=6|2001 3^Y W1, 4<=Y<=6|

The lower bounds follow from D=1 or 3 and the signed formulas for Y. This exhausts every collision case.

## Exhaustive terminal computation

[terminal-safety.js](terminal-safety.js) implements a finite-state transducer for the six single-separation variants. Its scan state remembers which prefix of the next scan tile has been consumed and the pending reversed-right-run digit; exit emits the same pair output and tail delta as section-rle.js. The two initial states guess the parity of the reversed tail; a valid exit exists in exactly the correct parity by the pending-digit rule. On every accepted input path the computation rejects any F0 gap other than 2 or 3 (including F1 and end of input), and for 1LA a gap-2 gate requires the next symbol to be 0. This latter requirement is checked in both parity branches.

Start from the union of the regular languages in the preceding three displays (including the three shortage languages). The tail NFA explicitly loops over arbitrary 3-runs and arbitrary 200 blocks. At each step take its product with the transducer, checking unsafe prefixes with coaccessible input states, and construct the image of the odd branch only. Leading 3 symbols are removed from the image, which is sound by the leading-transport identity. Even branch paths are still checked for safety, but are not added to the image. Epsilon closure, subset determinization and partition refinement preserve the language; there is no widening or finite word-length cutoff. The following numbers of DFA states, including the final one-state empty language, are reproduced by running node terminal-safety.js:

```json
{
  "0RA": [
    28,
    14,
    14,
    13,
    11,
    9,
    8,
    6,
    1
  ],
  "1RA": [
    28,
    14,
    14,
    13,
    11,
    9,
    8,
    6,
    1
  ],
  "0RE": [
    28,
    14,
    14,
    13,
    11,
    9,
    8,
    6,
    1
  ],
  "1LB": [
    28,
    14,
    14,
    13,
    11,
    9,
    8,
    6,
    1
  ],
  "0RB": [
    28,
    26,
    24,
    20,
    20,
    17,
    19,
    12,
    11,
    11,
    11,
    10,
    1
  ],
  "1LA": [
    28,
    26,
    26,
    22,
    23,
    19,
    18,
    11,
    10,
    11,
    10,
    8,
    3,
    1
  ]
}
```

Thus each terminal case has at most 13 additional returns before the first even return. These are finite language-emptiness calculations, not a sample of counter values. The previous prefix reductions may take arbitrarily many returns.

### Transfer to 0LE

The previously proved gap-3 1LA/0LE equivalence (section-defect.md) extends to gap 2 whenever the next gap is 0. At this scan point write the unread suffix after gap 2 as 0U. For 1LA, F0/LA exits A0 in four steps with left 00U and right runs [1,1,Q]; the first pair pushes 2 in five more steps, leaving left 200U. For 0LE, F0/E0 reaches A1 in five steps with left 0U, first right run 2, separation 2, second run 1, then Q with the ordinary separation. The common gap-0 exit takes three steps. The double-separation decoder with (a,b)=(2,1) pushes chronological 0,0,2 in 21 steps, leaving left 200U. Both leave A0 with identical right remainder Q with its first run incremented, and the same left list; the 0LE path costs 20 more successful moves. Thus both canonical endpoints and safety agree for this gate, also in an arbitrary preceding scan context (Q is the common old right tail). The automaton's extra guard certifies this condition for every terminal gap-2 gate. Elsewhere only gap-3 gates and common returns occur. This proves the claimed seventh variant.

## Scope

This replaces the non-LC extra-slack condition with the ordinary inner-funded condition. It does not show that the next even endpoint is clean or inner-funded, or that authentic blank-tape runs maintain these inequalities. In fact prepared underfunded clean prefixes can halt in all nine machines. Multiple simultaneous deficits and dirty endpoints remain the principal mathematical obstruction. No Lean source proof or new global Cover is claimed.
