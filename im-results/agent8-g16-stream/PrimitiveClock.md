# G16: a primitive clock for all sixteen literal machines

**Result (symbolic tape calculation and paper composition; not yet Lean kernel accepted).** The exact source rule costs in the two G16 families are affine. They give a BigInt recurrence for the ordinary-transition count between any valid common-map sections, including the terminal power hit. For a first hit at zero-based map index h, the ordinary count plus final halt query is at most

    1411 + 32 (h+1) (39+8h)^2.

This is a conditional source-clock result, not a claim that a hit occurs, that all-time safety holds, or that a local weighted Cover is discharged. It addresses the missing score bound in the external G16 equivalence for H131/H421/H422 (16 literals). The source is pinned to [upstream revision 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b](https://github.com/Yeyito777/bbchallenge-discoveries/tree/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16/rocq/theories), particularly Tape.v, Fam1.v, Fam2.v, Generic.v, and M01.v–M16.v. The upstream reachability proofs are axiom-free but do not state a primitive clock. The present calculation reuses their exact shape/rule interfaces; it does not assert a cross-assistant trusted import.

## Source-rule certificate

Run `node G16PrimitiveClock.js > reproduced.json`. The output is the same schema as [primitive-clock-receipt.json](primitive-clock-receipt.json). Variables are p,n,y,q,x,cur,e, with affine coefficients ordered as constant then these seven variables. Each raw rule partitions each natural parameter into 0,1,2,3,4, or 5+u for arbitrary u>=0. All 9,369 regions pass, with no unresolved positivity or opaque-tape read. Unlike a bounded numerical test, the latter region is symbolic. Both tape sides are lists of runs whose lengths are affine expressions; L and R are distinct opaque arbitrary stream tails and Z is the infinite zero stream. The right list includes the scanned cell. Ordinary transitions manipulate a single cell only after proving the length strictly positive. An exact unchanged-symbol self-loop on a run of ones is compressed into that many identical primitive moves. Such a sweep is justified by induction on the specified run length. Coefficientwise nonnegativity proves legal lengths for every substitution. Merging identical runs, dropping identically zero runs and absorbing terminal zeros into Z are stream identities; no unknown suffix is read. Exact coefficientwise target equality thus proves the symbolic trace for every natural substitution, subject to correctness of the small JS checker and the transcription of upstream shapes. For ls2 the checker instead reaches the literal undefined instruction without any earlier undefined query. Mirroring swaps both directions and tape orientation but not the count.

The table below gives each rule's constant. All machines have round slope 2*n, odd slope y, cross slope e, top slope p, ls slope n; family 1 alone has even slope 2*p and tail slope 2*x. No other variable has a nonzero coefficient. These parameter names are exactly those of the respective raw Rocq rules, not the common-map stage coordinates.

| M | family | round | even | odd | cross | tail | top | ls | ls1 | ls2 | ls3 | start |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 11 | 24 | 19 | 3 | 214 | 14 | 9 | 7 | 14 | 17 | 778 |
| 2 | 1 | 11 | 24 | 19 | 3 | 214 | 14 | 9 | 7 | 14 | 17 | 778 |
| 3 | 1 | 11 | 24 | 19 | 3 | 214 | 14 | 9 | 7 | 14 | 17 | 777 |
| 4 | 1 | 11 | 24 | 19 | 3 | 214 | 14 | 9 | 7 | 14 | 17 | 777 |
| 5 | 1 | 11 | 24 | 17 | 3 | 208 | 14 | 9 | 5 | 14 | 15 | 749 |
| 6 | 1 | 11 | 24 | 17 | 3 | 208 | 14 | 9 | 5 | 14 | 15 | 748 |
| 7 | 1 | 13 | 28 | 19 | 5 | 230 | 16 | 11 | 5 | 22 | 17 | 842 |
| 8 | 2 | 19 | 10 | 9 | 7 | 327 | 11 | 17 | 8 | 43 | — | 1291 |
| 9 | 1 | 13 | 28 | 19 | 5 | 230 | 16 | 11 | 5 | 22 | 17 | 838 |
| 10 | 2 | 21 | 10 | 11 | 9 | 353 | 11 | 19 | 10 | 47 | — | 1411 |
| 11 | 1 | 13 | 28 | 19 | 5 | 230 | 16 | 11 | 5 | 22 | 17 | 842 |
| 12 | 2 | 19 | 10 | 9 | 7 | 327 | 11 | 17 | 8 | 43 | — | 1291 |
| 13 | 2 | 21 | 10 | 11 | 9 | 353 | 11 | 19 | 10 | 47 | — | 1411 |
| 14 | 2 | 21 | 10 | 11 | 9 | 353 | 11 | 19 | 10 | 47 | — | 1405 |
| 15 | 2 | 13 | 8 | 21 | 3 | 289 | 9 | 11 | 20 | 34 | — | 1156 |
| 16 | 2 | 13 | 8 | 21 | 3 | 289 | 9 | 11 | 20 | 33 | — | 1156 |

The verifier additionally compared the composed count and complete section tape with independent primitive simulation through the first 64 blank-root map transitions for each literal (1,024 macro returns). It also checked 64 prepared power-hit sections, at P=6,14,30,62 for each machine, including the exact final undefined query. Total primitive successful moves checked: 2,883,402. Prepared sections are not claimed reachable. These concrete checks supplement the universal symbolic rule calculation, not replace it.

## Exact composition

Write raw costs R_round(n), R_even(p), R_odd(y), R_cross(e), R_tail(x), R_top(p), R_ls(n), R_ls1, R_ls2, R_ls3. With k zigzag rounds ending at residual r=b, each consumes two units of residual r; the round parameters are b,b+2,...,b+2(k-1). Therefore the exact zig cost is

    Z(k,b) = k R_round(b) + 2 k(k-1).

For already processed run lengths rr, pass costs

    V(rr) = sum_{e in rr} R_cross(e-2) + 3 R_cross(0) + 6.

The extra terms are the fixed tail [6,4,2]. They are independent of the traversed current run parameter. This identity uses the common cross slope one.

At a valid section s=[a0,...,a_(d-1)], first pay R_tail(a0-3), set r=a0+2 and rr=[]; process successive x=a_i:

- Even r=2m+2: family 1 pays Z(m,1); family 2 pays Z(m+2,0). For a nonlast x, add R_even(x+m-2) in family 1 or R_even(x+m+1) in family 2. Append r/2+2 to rr and carry r <- x+r/2-2.
- At an even final x, add R_top(x+m) in family 1 or R_top(x+m+1) in family 2; append r/2+2 to rr and set P=x+r/2.
- Odd r=2m+3: family 1 pays Z(m,2)+R_odd(m+2); family 2 pays Z(m+2,1)+R_odd(m+3). Add V(rr) and return rr followed by (r+9)/2, x+(r+3)/2 and the untouched suffix.

Top stage:
- P=2: add R_ls2, then the next query is undefined.
- Even P=2j+4: family 1 adds R_ls(2j)+Z(j,1)+R_top(j); family 2 adds R_ls(2j+1)+Z(j+1,0)+R_top(j+1). Append P/2+1 to rr and replace P by P/2-1.
- P=1: add R_ls1. Family 1 P=3: add R_ls3. Otherwise family 1 P=2j+5 adds R_ls(2j+1)+Z(j,2)+R_odd(j+2); family 2 P=2j+3 adds R_ls(2j)+Z(j,1)+R_odd(j+2). In all odd cases add V(rr) and return rr followed by (P+1)/2+3 and (P+1)/2.

These are direct substitutions into the upstream Fam1/Fam2 zig/pass composition. The executable `macro` implements them. For a first hit at index h, add R_start, the exact macro costs at indices 0 through h, then 1 for the undefined query. All intermediate moves exist by the source rule calculation. The top halving reaches 2 iff P+2 is a power of two. Thus the recurrence counts the actual primitive run, not merely macro transitions.

## Uniform quadratic single-section bound

Let S=sum s, d=length s. Validity gives d<=S and each entry is positive. The successive carry parameters satisfy r_0=a0+2 and r_{i+1}<=a_{i+1}+r_i/2, so each r_i<=S+2 and sum r_i<=2(S+2) (sum the recurrence over the visited prefix). At a final even carry P=x+r/2<=S+1. Each carry stage uses at most r/2+1 rounds, so all carry zig rounds total at most 2S+2. Top parameters halve or terminate, with sum <=2(S+1); each top stage uses <=P/2 rounds, hence <=S+1 further rounds. A conservative combined total is 3S+3.

Every round costs at most 21+2(S+4)=2S+29. At most S carry stages plus S+1 top stages, with at most two non-round raw rules per top stage and one per carry stage, give <=3S+2 such rules. Their costs are <=3S+40 (use the affine table and the displayed stage parameters, x<=S, r<=S+2, P<=S+1). The pass, if present, crosses <=2S+4 runs, each of length <=S+4 including the fixed tail, at cost <=S+11 each. Tail costs <=353+2S. Add one for a possible terminal query. The sum

    (3S+3)(2S+29) + (3S+2)(3S+40)
      + (2S+4)(S+11) + 353 + 2S + 1

is <=32(S+20)^2 for all S>=4, proving the claimed per-section bound. On a safe prefix, the common-map run-mass theorem gives S_i=19+8i, and the startup cost is <=1411. Sum the increasing per-section bound over i=0,...,h to obtain 1411+32(h+1)(39+8h)^2.

For scale: put H=2^(2^62). If h<=H, the score is <=2^19 H^3 (since h+1<=2H and 39+8h<=64H). The repository's [exact champion count](../../results/2026-11-24-champion-exact-attainment.md) includes a second countdown iteration with b=2^63-1, costing at least 4^b=2^(2^64-2), by the displayed nonnegative cost formula (5*4^b>=9b for b>=1). Therefore any first G16 hit at h<=H is strictly below the champion, with an enormous margin. This arithmetic comparison is paper-level, not yet a Lean theorem. It does not bound when a hit must occur. A local weighted leaf additionally needs the receiving exact-literal source bridge and its normalization delay.

## Next proof edge

The current best reported finite G16 trace reaches 53 top events (Agent27) without a hit. Do not use the clock as a substitute for the missing all-time decision. Port the raw rule certificates to the repository's original-machine counted-step interface, preferably with an executable proof-producing run/sweep checker shared by all 16 literals, then compose the exact recurrence and uniform bound with a checked common-map hit/nohit witness. A positive arithmetic hit would then have a score-bound path without simulating its primitive moves. A nonhit proof requires the all-time source bridge but not the clock. Preserve all 16 exact receiving leaves; no parent decrement is warranted yet.
