# Borrowed counter clocks and an infinite prepared halting cylinder

**Mathematical result (paper-level, not source-Lean accepted).** For all nine exact alternating-gap holdouts, the five-return identity extends to a dynamically borrowed leading run: it needs only one gap-3 before the suffix step and enough gap-3 symbols after it. This yields an exact arbitrary-depth clean-vector first-even event and an explicit infinite family of prepared halting cylinders common to all nine machines. The latter is a counterexample to any proposed invariant containing all clean positive vectors. Neither establishes that the authentic blank orbit reaches a cylinder or avoids every halt. No global Cover or Canonical37 decrement follows.

## 1. Signed shift and the sharp local lifting rule

Use the canonical map S and successful primitive cost c of [section.md](section.md), [section-1LC.md](section-1LC.md), and [section-defect.md](section-defect.md). All nine share the elementary prefix laws in [nested-odd.md](nested-odd.md). Write ell(U) for the length of the initial gap-3 run of U (zero for an empty word or a different first symbol). For an integer h with h+ell(U)>=0, let shift_h(U) replace that run length by h+ell(U). No negative run is ever a tape word.

Suppose S(W)=Q is odd. The old five-return identity required L>=3 for 3^n 20 3^L W. In fact the exact conditions sufficient for the same five moves are

    L >= 1,   L + ell(Q) >= 3.

The first three odd countdowns consume one leading 3, giving 3^(n+3) 200 3^(L-1) W. The fourth uses the 200 prefix substitution, giving 3^(n+4) P(3^(L-1) Q), where P(xV)=2(x-2)V. By the second inequality the argument of P begins with at least two 3 symbols. Hence the fifth is the 21/3 rule, and the endpoint is exactly

    3^(n+6) 20 shift_(L-3)(Q).

The successful primitive cost is unchanged: c(W)+50n+10L+254. No gate is introduced except those actually in S(W). For an even suffix output S(W)=20 Q or a halt query, L>=1 suffices for the four-return (or three-return plus query) law in the older note.

Let U_j=S^j(U), with r odd outputs U_1,...,U_r, and let ell_j=ell(U_j). For an arbitrary signed offset m for which the displayed initial word exists, require

    m - 3j + ell_j >= 1      (0 <= j < r),
    m - 3r + ell_r >= 0.

Then

    S^(5r)(3^n 20 shift_m(U)) = 3^(n+6r) 20 shift_(m-3r)(U_r).

All 5r outputs are odd, and the exact cost is

    C_r(U) + r(50n+10m+254) + 135r(r-1),

where C_r(U) is the cost of the r suffix returns. To prove this, strip the current ell_j from U_j, apply the local rule with actual length L_j=m-3j+ell_j, and note ell_(j+1)>=ell_j by the ordinary leading-3 substitution. The next actual length must be nonnegative; all intermediate states have nonnegative runs. The suffix costs differ from those of the stripped word by 10ell_j, canceling the extra 10ell_j in the wrapper surcharge. This is an induction on r, not a heuristic extrapolation.

If the next suffix event is even or a halt query, also require L_r>=1. Equivalently a sufficient signed budget for the complete odd phase and terminal event is

    D(U) = max_{0<=j<=r} (3j+1-ell_j).

For S(U_r)=20 Q, the next four outer moves end in

    20 3^(n+6r+3) 4 shift_(m-3r-1)(Q)

and cost c(U_r)+40n+210r+10m+171. For a suffix halt query the next three odd returns and query cost c(U_r)+34n+192r+4m+152. The latter uses the leading-3 halt surcharge 4ell_j, not the live-return surcharge 10ell_j. The total costs add the preceding 5r-return sum.

## 2. Arbitrary-depth clean first-even event

Define a clean vector x=(x_0,...,x_k) by the prepared canonical word

    E(x) = 20 3^x_0 4 3^x_1 4 ... 4 3^x_k 2.

This is a statement about any such prepared word, not just a finite observed root trajectory. If

    x_k >= 1,
    x_i >= 9*5^(k-i-1)     (0 <= i < k),

then the first even output occurs at exactly 5^(k+1)-1 canonical returns, every preceding output is odd, and the output is E(y) with

    y_0 = 6*5^k - 3,
    y_(i+1) = x_i - 9*5^(k-i-1)     (0 <= i < k),
    y_(k+1) = x_k.

There are zero F0 gates in this complete interval; all nine variants agree. Zero y components are legal.

Proof: S(2)=20 3 2 (even), cost 37. A word 4 3^m U first takes one odd return to 3 20 3^m U at cost 21. If U has r odd returns and then its terminal event, and m>=D(U), the wrapper has 5r+4 odd returns preceding its terminal event. Its initial leading-3 length is zero, then for t=1+5j+d (0<=d<=4) its leading length is 1+6j+d, through t=5r+4. The increases are 1 or 2, so 3t+1-ell_t is strictly increasing, and the new deficit is 9r+9. The base U=2 has r=0, D=1. Induction from the rightmost separator gives r=5^h-1 and D=9*5^(h-1) after h>=1 such 4 wrappers, exactly the thresholds above. For the outer 20 wrapper without the first 4 step, r_outer=5r+3. The even-output formula gives the stated vector by merging the shifted leading run of each inner even output. The cost follows by accumulating the two surcharges in section 1, with n=1 on the inner 4 wrappers and n=0 at the outer 20. The explicit O(k)-arithmetic routine firstEvenClean implements this calculation (apart from BigInt size costs).

This regime is not a self-sustaining pump: the newly created y_0=6*5^k-3 is strictly below the threshold 9*5^k of the next larger full-depth event. Counter depletion must be handled. The next theorem explains why a naive broadening of the clean family cannot work.

## 3. A common prepared halting cylinder

For arbitrary natural n and arbitrary finite natural gap suffix W, all nine literal machines halt from the prepared canonical word

    3^n 20 3^12 4 3^2 4 W

after 35 successful canonical returns followed by the F1 query, with exactly 8938+354n successful primitive transitions from the prepared section (add one if counting execution of the undefined halt transition). There are no F0 queries. This family includes positive clean vectors E(12,2,x_2,...,x_k) with every x_i>=1. It is not a claim about their blank ancestry.

Proof for n=0, with W unchanged throughout: let V=4 3^2 4 W. Its first five odd returns, using the elementary prefix and countdown rules, are

    V_0 = 4 3^2 4 W
    V_1 = 3 20 3^2 4 W
    V_2 = 3^2 20 2 3 4 W
    V_3 = 3^3 20 1 3 4 W
    V_4 = 3^4 200 3 4 W
    V_5 = 3^5 21 3 20 W.

Costs 21,45,55,65,95 sum to 281. The signed lifting rule with m=12 gives 25 outer odd returns at cost 4851, ending at 3^30 20 3^2 21 3 20 W. Now the suffix 21 3 20 W has one odd return to 3^2 20 20 W at cost 35; L=2 is sufficient by the new condition. Five further outer returns cost 1809, ending at 3^36 20 3 20 20 W. Here L=1 and the suffix 20 20 W returns to 3 20 1 0 W at cost 35. The first three countdowns and fourth substitution cost 1664, ending at 3^40 21 20 10 W. The fifth is not the standard five-return lift. The exact scan consumes the continuation 212, then exits on 0, yielding 3^43 10 W at cost 439 (scan 160+12+3, decode 264). The next F1 query costs 175. Total 4851+1809+1664+439+175=8938. Prepending n copies of 3 shifts each of the 35 odd outputs unchanged, charging 10n each, and the query charges 4n more.

The signed rule also gives an arbitrary-depth halting tower. Let U_0=4 3^12 4 3^2 4 W. One initial odd move to 3 E(12,2;W) followed by the above proof gives r_0=36 odd returns then a query, cost 9313. Its deficit D(U_0)=65: the base E has leading lengths j=0..25 in blocks 6*floor(j/5)+(j mod 5), then the five-step block to 36, then lengths 37,38,39,40,43; max(3j+1-ell_j)=63, and the extra 4 wrapper raises it by 2. In particular for m>=65,

    20 3^m 4 3^12 4 3^2 4 W

has 183 odd returns then the query (184 attempts). Recursively set U_(j+1)=4 3^m_j U_j with m_j>=D(U_j). Then r_j=37*5^j-1 and, for j>=1, D(U_j)=333*5^(j-1), from the exact leading-length formula in section 2. An outer 20 3^m U_j with m>=D(U_j) has 185*5^j-2 odd returns then the query. The successful costs are obtained by the halt recurrence in section 1 and the initial cost-21 4 steps. No F0 is introduced at any depth. This gives explicit forbidden cylinders of unbounded depth for any genuine safety invariant, rather than only finite bad prepared configurations.

## 4. Executable mechanism and evidence

[borrowed-counters.js](borrowed-counters.js) implements a bounded recursive odd-prefix driver. With a caller budget B it requires B-3j+ell_j>=1 before each executed step and >=0 at the endpoint. A countdown of k returns consumes 2k units of current room; a lifted k-suffix block consumes 9k units. The new recursion may borrow the suffix-generated leading symbols during a five-block, so its cap is not floor(m/3). The recursion limit decreases by at least five and each recursive input omits the displayed prefix. A failed budget, nonodd event, or direct-call cap returns only an exact already-executed prefix. No unknown is converted into a nonhalt.

Run node test-borrowed-counters.js in this directory. The checked deterministic diagnostics comprised 4,500 random exact bounded odd-prefix comparisons (including signed budgets), 225 full-depth clean-vector comparisons up to 3,124 returns, 207 arbitrary-suffix/first-lift cylinder comparisons, and exact old/new root trajectory equality at 10^18 returns for all nine. Root equality included endpoint, successful primitive cost, gate counts and even count. Direct-call counts dropped from 26,449 to 6,027 for 0RE/1LB, from 21,077 to 4,378 for 0RB, from 21,501 to 4,924 for 1LA/0LE, from 31,059 to 5,809 for 1RA, from 28,053 to 5,699 for 0RA, from 24,594 to 5,238 for 1LC, and from 28,544 to 4,961 for 0LC. These tests are diagnostics of the paper-level maps, not a substitute for their symbolic justification. A first cost-test mismatch exposed and corrected the 18r error in the halt surcharge before any commit.

The main research question is now more specific: analyze the genuine clean-event counter depletion and exclude (or reach) the explicit common halting cylinders, plus all other F1 branches. The clean vector alone is not an invariant. Neither the finite 10^18 replays nor the unbounded prepared cylinder theorem resolve the authentic blank root. Local container and Python failed before command execution (ClientError); the JS code was executed in the available runtime, and no Lean compilation is claimed.
