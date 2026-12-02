# Nested five-return acceleration of the canonical section

**Paper-level exact identity, not a global nonhalting certificate or Lean-accepted result.** Applies to the six tables covered by [section.md](section.md). Write S for the counted canonical return, using concatenation of gap symbols (not tape bits). An output is odd or even according to the length of the reversed tail V in that scan. A halt query is a third outcome. The odd output starts in 3 or 4; the even output starts in 20. This classification follows directly from the decoder: the initial symbol of V is 1, and the sole V=[1] case has a=2.

## Prefix substitution

Let c(U) be the successful primitive cost of S(U), with the usual convention excluding the undefined instruction. Write S(U)=Q for odd, or S(U)=20Q for even (Q nonempty). Let P(xW)=2(x-2)W for x>=3. Direct comparison of the scan/decoder gives:

| Input | Odd suffix | Even suffix | Halt surcharge |
|---|---|---|---|
| 3^n U | 3^n Q, cost c(U)+10n | 20 3^n Q, cost c(U)+10n | 4n |
| 3^n 200 U | 3^(n+1) P(Q), cost c(U)+10n+24 | 20 3^n 4 Q, cost c(U)+10n+16 | 4n+9 |

Indeed a leading 3 contributes 11 to V, costs 4 in the scan, and one 3 at decoder cost 6. The 200 continuation appends 12 and costs 9. In the odd case the initial 1 pairs with the appended 1, yielding 3; the pending 2 replaces the original pending 1 and changes the next emission x to 2(x-2) at extra cost 9. Thus 9+6+9=24. In the even case 12 pairs to 4, costing 7, so 9+7=16. Neither continuation enters F0 or F1.

The following elementary odd-output moves also follow directly:
- 3^n20gU -> 3^(n+1)20(g-1)U for g>=1, cost 10n+35.
- 3^n21 3^m U -> 3^(n+2)20 3^(m-1)U for m>=1, cost 10n+35.
- 3^n4U -> 3^(n+1)20U, cost 10n+21.
- 3^n0U -> 3^(n+1)U, cost 10n+15.

For the first rule repeat r<=g times; the exact summed cost is 10nr+5r(r-1)+35r.

## Main identity

For n>=0, m>=3 and any suffix U with odd S(U)=Q,

    S^5(3^n20 3^m U) = 3^(n+6)20 3^(m-3)Q.

All five outputs are odd, with total successful cost c(U)+50n+10m+254. The first three countdown returns yield 3^(n+3)200 3^(m-1)U. Their cost is 30n+135. The fourth uses the prefix substitution (P acts on the leading 3 of 3^(m-1)Q) to yield 3^(n+4)21 3^(m-2)Q, at cost c(U)+10n+10m+44. The fifth uses the second elementary rule at cost 10n+75. This establishes the identity and cost. There is exactly the same number of F0 gate encounters as in the suffix step.

For an even suffix output S(U)=20Q, m>=1 suffices: after the first three odd outputs the fourth is 20 3^(n+3)4 3^(m-1)Q, at total cost c(U)+40n+10m+171. For a suffix halt query the first three odd outputs are followed by the same F1 query, costing c(U)+34n+4m+152. The first three returns are identical to the countdown above; the respective fourth-step surcharges follow from the even or halt columns of the prefix table.

Inductively, if the first r suffix returns are all odd and m>=3r,

    S^(5r)(3^n20 3^m U) = 3^(n+6r)20 3^(m-3r)S^r(U).

The cost is exactly

    C_r(U) + r(50n+10m+254) + 135r(r-1),

where C_r(U) is the cost of the r suffix returns. Indeed the affine surcharge increases by 270 after each five-return wrapper. All 5r outputs are odd. This is valid for arbitrary finite natural gap words, without a bound on r, n, m or the untouched suffix.

## Executable recursion

[nested-odd.js](nested-odd.js) recursively extracts an odd prefix of the suffix trajectory up to min(floor(m/3),floor(remaining/5)), lifts it using the identity, and falls back to the exact countdown or a single canonical step whenever the bound is too small or an even/halt suffix is encountered. The recursive call has a strictly shorter input word (removes the displayed prefix), and its limit decreases by at least five; the outer loop strictly advances or returns. No extrapolation of a finite trace is used. [section-rle.js](section-rle.js) implements exact run arithmetic with safe integer checks; [section-affine.js](section-affine.js) also supplies arbitrary-precision BigInt canonical steps. The guarded affine-ray search in that latter file did not find an all-time pump in the initial 100,000 returns; the nested identity is a different mechanism, not a claimed cycle.

4800 generated wrapper comparisons against individual canonical steps checked odd, even and halt outcomes, including exact costs. Independent run-length execution of the first 10,000 root returns agreed with the recursive method in all six variants. Earlier RLE implementation matched the array reference on 12,000 generated words. All these are diagnostics; the symbolic derivation above is the justification for arbitrary runs. Local shell/Python execution failed with ClientError in this invocation, so no Lean kernel check is claimed.

## Exact finite root trajectories

At 10^18 canonical returns from the authentic seed C(202), with 32 initial successful transitions included:

| F0 | Successful primitive transitions | F0 encounters (all second gap 3) | Even outputs | Direct calls | Max recursion depth |
|---|---:|---:|---:|---:|---:|
| 0RE | 1675672926058056169694174365940626722 | 46 | 263 | 26449 | 24 |
| 0RB | 1179611502309737683075609513040630536 | 27 | 112 | 21077 | 24 |
| 1LA | 1298208760894903854228446955707711048 | 24 | 120 | 21501 | 24 |
| 1RA | 866716928142739863430019161824710110 | 29 | 155 | 31059 | 24 |
| 0RA | 1240020973929319669406640611701110786 | 48 | 218 | 28053 | 24 |

For 1LB, the exact 0RE path transfers until an encounter with second gap 1: the table in section.md shows the same endpoint and two additional steps at each encounter with second gap>=2. Thus for this finite interval 1LB has the same 10^18 returns and cost 1675672926058056169694174365940626814.

A further 0RE calculation at 10^24 returns gave cost 1481889057187698740687625620342214442827445501088, 371 even outputs, 65 F0 encounters (all second gap 3), 68622 direct calls, recursion depth 33. The 1LB finite transfer adds 130. The trace has 123 final gap runs. An attempted much larger job timed out and is not included. No root halt was found; these horizons are not universal safety.

Reproduce with the CLI in this directory (see README). The main remaining mathematical obstacle is the sequence of even outputs and the legality of all future F0 encounters; finite safety does not remove any representative from Canonical37.
