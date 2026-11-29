# Residual 1RE/1759: self-extending double binary counter (computational conjecture)

**Classification:** intermediate computational discovery. The counter structure and cost identities below are empirically reproduced, not yet a universal Lean theorem. No nonhalting proof is claimed.

## Exact residual

The one-hole partial machine is

| State | Read 0 | Read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 1RC |
| C | 0RD | 1RF |
| D | 0RE | 1LA |
| E | 1LD | 1RE |
| F | 0LA | **undefined** |

The undefined transition is F1. If the blank-tape run reaches F1, the completion assigning HALT there halts with score one more than the number of transitions already executed. If F1 is proved unreachable, every completion of this cylinder is nonhalting.

## Hub family

After 41 steps from blank, the machine reaches state F scanning a blank cell immediately to the right of a contiguous block of seven ones. The observed hub configurations (H(n)), for (n\geq1), have:

- state F;
- current cell blank and the entire right tail blank;
- exactly (2n+5) ones immediately to the left of the head;
- head position (n+6), with the one-block occupying positions (1-n,\ldots,n+5).

In the repository's (Z0=\langle state,L,R\rangle) convention:
[
H(n)=\langle 5,\;[false]\mathbin{++}\operatorname{replicate}(2n+5,true),\;[]\rangle.
]

The observed hub times fit
[
T(n)=48\cdot2^n+3n^2+8n-66.
]
The first values are:

| n | Steps from blank |
|---:|---:|
| 1 | 41 |
| 2 | 154 |
| 3 | 369 |
| 4 | 782 |
| 5 | 1,585 |
| 6 | 3,162 |
| 7 | 6,281 |
| 8 | 12,478 |
| 9 | 24,825 |
| 10 | 49,466 |
| 11 | 98,689 |
| 12 | 197,070 |
| 13 | 393,761 |
| 14 | 787,066 |
| 15 | 1,573,593 |

Thus the observed hub-to-hub duration is
[
T(n+1)-T(n)=48\cdot2^n+6n+11.
]

## The double-counter structure

The important observation is that each hub interval contains **two complete passes of the same little-endian binary counter**, each with (n+1) bits.

Let (k=n+1), and let (b_0,\ldots,b_{k-1}\in\{0,1\}) be little-endian bits. A stable counter snapshot is state E with the head on a leading blank, and tape word
[
0\;1\;b_0\;1\;b_1\;1\;\cdots\;1\;b_{k-1}\;1.
]
The delimiter cells are all 1. The bit word enumerates
[
0,1,2,\ldots,2^k-1
]
in ordinary binary order (least significant bit nearest the head).

There are two such passes:

1. **Pass 1:** the encoding ends at the final delimiter.
2. **Pass 2:** the same encoding has one additional terminal 1 after that delimiter.

For either pass, the observed transition from counter value (i) to (i+1) takes exactly
[
8+4\,\operatorname{trailingOnes}(i)
=8+4\,v_2(i+1)
]
steps. Summing over all (2^{n+1}-1) increments gives the same pass cost
[
S_n=24\cdot2^n-4n-16.
]

The observed hub interval decomposes as follows:

| Phase | Steps |
|---|---:|
| Enter pass 1 from (H(n)) | (2n+7) |
| Complete pass 1 | (S_n) |
| Bridge from pass 1 to pass 2 | (4n+12) |
| Complete pass 2 | (S_n) |
| Finish pass 2 and reach (H(n+1)) | (8n+24) |

Consequently,
[
\begin{aligned}
T(n+1)-T(n)
&=(2n+7)+S_n+(4n+12)+S_n+(8n+24)\\
&=48\cdot2^n+6n+11.
\end{aligned}
]

Concrete observed decompositions:

| n | Counter width | Values per pass | Entry | Pass 1 | Bridge | Pass 2 | Final | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 4 | 9 | 28 | 16 | 28 | 32 | 113 |
| 2 | 3 | 8 | 11 | 72 | 20 | 72 | 40 | 215 |
| 3 | 4 | 16 | 13 | 164 | 24 | 164 | 48 | 413 |
| 4 | 5 | 32 | 15 | 352 | 28 | 352 | 56 | 803 |

This is substantially more informative than merely observing exponential hub times: the dominant work is two identical binary enumerations, with explicit carry costs, separated and terminated by linear-length macros.


### Arithmetic identities (conditional on the observed macros)

Put (k=n+1). Since the increment from (i) to (i+1) costs (8+4v_2(i+1)),
[
\begin{aligned}
S_n
&=8(2^k-1)+4\sum_{j=1}^{2^k-1}v_2(j),\\
\sum_{j=1}^{2^k-1}v_2(j)
&=\sum_{r=1}^{k-1}(2^{k-r}-1)
=2^k-k-1.
\end{aligned}
]
Hence (S_n=12\cdot2^k-4k-12=24\cdot2^n-4n-16). This summation is a proved arithmetic identity; its application to the machine remains conditional on the empirically observed increment macro.

If the five observed phase macros are established for every (n\geq1), then
[
T(n+1)-T(n)=48\cdot2^n+6n+11.
]
Together with (T(1)=41), summing this recurrence gives (T(n)=48\cdot2^n+3n^2+8n-66). The recurrence and closed form are therefore mathematically equivalent; only the machine-level macros remain to be proved.


### Candidate inductive increment lemma

For a little-endian bit list, define the increment recursively up to the first zero:
[
\operatorname{inc}(false::bs)=true::bs,\qquad
\operatorname{inc}(true::bs)=false::\operatorname{inc}(bs).
]
It is undefined on the all-ones list (that is the pass boundary). The observed cost has the matching recursion
[
c(false::bs)=8,\qquad c(true::bs)=4+c(bs),
]
so (c(bs)=8+4r), where (r) is the number of leading 1s in the little-endian list. The intended Lean theorem is
[
\operatorname{run0}(table,c(bs),C_n(bs,extra))
=\operatorname{some}(C_n(\operatorname{inc}(bs),extra)),
]
for either value of the terminal-marker flag. A carry-state family indexed by the number of leading 1s should expose the four-step recursive macro; the terminal zero case resolves the carry in eight steps. The extra marker in pass 2 is to the right of the active prefix, so the same increment lemma should apply to both passes. This is a proof target inferred from the traces, not a proved theorem.


### Alternative short proof route: protect the F entry

The only transition entering F is C1=1RF. In every simulated occurrence, C1 scans the rightmost 1, so its right neighbor is blank; the resulting F configuration therefore scans 0. A proof of the invariant
[
q=C\;\land\;\text{scanned symbol}=1
\quad\Longrightarrow\quad
\text{right neighbor}=0
]
would immediately exclude F1 and prove every completion nonhalting, without needing the full counter-growth theorem. The simulator checks this property at every C1 visit in its horizon.

The displayed one-clause property may not itself be inductive over arbitrary configurations; a stronger finite-window or `SafeTail/Stack` invariant may be needed to establish it. This is worth testing alongside the counter macros, especially because it could yield a shorter Cover proof.

## Reproduction and scope

Run:

```sh
node im-results/agent47-raw132-rf-common/simulate_1re1759.js
```

An optional first argument changes the simulation horizon. The script checks:

- the hub shape and (T(n)) formula;
- both counter passes enumerate every value in order;
- each increment has cost (8+4\operatorname{trailingOnes}(i));
- the entry, bridge, and final costs above;
- every observed C1 transition is at the rightmost 1;
- F1 is not reached.

At 2,000,000 transitions, it completes the intervals (n=1,\ldots,14), and enters the (n=15) interval. The (n=15) first pass has 35,534 of 65,536 counter values observed at that cutoff. This is computational evidence only.

The finite Lean file `Raw132LD1759Hub.lean` currently checks the blank-to-(H(1)) path and the first three hub-to-hub paths. It does **not** prove the general counter macros or nonhalting.

## Formal proof target

The structure suggests the following Lean lemmas, using `run0_add` to compose them:

1. **Entry:** `run0 table (2*n+7) (H n) = some (Pass1 n 0)`.
2. **Increment:** for either pass, the run from value (i) to (i+1) has length (8+4\operatorname{trailingOnes}(i)). This should be proved by induction on the carry length.
3. **Bridge:** pass 1 at all ones reaches pass 2 at zero in (4n+12) steps.
4. **Final:** pass 2 at all ones reaches (H(n+1)) in (8n+24) steps.

These yield a universal positive-length run (H(n)\to H(n+1)), hence arbitrarily long defined runs and exclusion of F1. The exact increment-cost sum above is elementary once the macro is proved.

A useful proof-engineering template is `im-results/agent10-raw108/Raw108RF62.lean`, which packages a binary-counter evolution as `Section`, `next`, `cost`, and an `advance` theorem, with sweep macros. The 1RE/1759 encoding and macros are different and must be established independently; the template is structural guidance only.
