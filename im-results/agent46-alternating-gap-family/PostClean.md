# Exact post-clean counter-depletion macro

Paper-level theorem on the existing exact canonical gap-word maps (not a Lean acceptance or a blank-root verdict). This extends the full-depth event of [BorrowedCounters.md](BorrowedCounters.md), whose generated first counter is too small to repeat that event directly.

Write E(x)=20 3^x0 4 3^x1 ... 4 3^xk 2. Let k>=2, p=5^(k-1), x0=6p-3, xk>=1. Require xi>=9*5^(k-i-1) for 1<=i<k, and an additional 2 at i=1 for odd k, or 1 for even k. The following **unbounded-depth** transfers hold.

* Odd k, all nine literal variants: exactly two even outputs, no F0 or F1. After 25p+5 successful canonical returns the endpoint is
  E(10p+11,17p-10,x1-9*5^(k-2)-2,x2-9*5^(k-3),...,x_(k-1)-9,xk).
* Even k, 0RE and 1LB: exactly four even outputs, precisely one F0 with second gap 3, no F1. After (55p+142)/3 successful canonical returns the endpoint is
  E(22p+34,x1-9*5^(k-2)-1,x2-9*5^(k-3),...,x_(k-1)-9,xk).
  Both variants have identical endpoint and return count, with 1LB costing two additional primitive transitions.

All counters are natural, including zero residues. The executable additionally computes the exact primitive cost using only recursive arithmetic and finite prefix identities. The result is not an all-time safety invariant: the endpoint need not satisfy the same macro hypotheses.

## 1. Random access to the partial clean clock

Let V_i=4 3^xi ... 4 3^xk 2, V_(k+1)=2. The inner full-depth conditions imply V_i has 5^(k-i+1)-1 odd outputs before its even return. For 1<=t<5^(k-i+1), write t=1+5a+d, 0<=d<=4, n=1+6a. Following the first 4 step and a complete five-block lifts, the word is 3^n 20 shift_(xi-3a)(V_(i+1)(a)). Here V_i(t)=S^t(V_i). The prefix cost is

    21 + C_(i+1)(a) + a(304+10xi) + 135a(a-1).

For d=0 this is the answer. For 1<=d<=3 replace the first 3 after 20 by gap 3-d, increase n by d, add d(10n+35)+5d(d-1). For d=4 the word is 3^(n+4)21 shift_(xi-3a-2)(V_(i+1)(a+1)); add 30n+135 + C_(i+1)(a+1)-C_(i+1)(a) + 10n+10(xi-3a)+44. The signed shift is defined in BorrowedCounters. The existing deficit formula ensures sufficient actual leading run at every countdown. This proves random access by induction on remaining depth; costs for adjacent child times can be memoized. It is not a trace-fitting rule.

## 2. Dirty wrappers and their exact clock

Define A_0(X,U)=20 3^X U and A_1(X,U)=201 3^X U. Suppose U has r odd returns then one even output 20 Q, no gates; leading run ell_j has increments at most 2 along the odd phase. Then D=3r+1-ell_r is its maximum signed deficit. For type a=0 require X>=D; for type a=1 require X>=D-1. The wrapper has

    r' = 5r+3-2a
    ell' = 6r+3-2a
    even endpoint = 20 3^ell' 4 shift_(X-3r-1+a)(Q).

If C counts the r odd returns and e the following even return, the wrapped costs are

    C' = C+r(10X+434-90a)+135r(r-1)+135-100a
    e' = e+30r+10X+36-10a.

For type zero this is exactly the signed lifting lemma followed by three countdowns and an even return. For type one, the initial countdown takes 201 to 200 at cost 35. If the suffix has an odd return, the next two steps (200 substitution and 21 countdown) give 3^4 20 shift_(X-2)(U_1) at combined initial-three cost c(U)+10X+124. The remaining r-1 suffix odd returns are lifted normally, followed by three countdowns and the even substitution. If r=0, only the initial countdown and even substitution occur. The formulas follow by summing these costs; the leading increments remain <=2, including the initial type-one increments 1,1,2. Thus the stated maximum deficit is valid recursively. Starting with U=2 (r=C=0, e=37, ell=0, Q=32), induction computes an arbitrary nested dirty stack's exact first even, whose endpoint is clean.

## 3. First collision: odd depth

Set j=(10p-7)/3, n=6j. The outer lift of j odd returns of V_1 is legal: the signed deficit is increasing and x0-3j+ell_j=1. The partial clean clock gives after 5j returns

    3^n20 3 20 3^X W,

where X=x1-6*5^(k-2)+1 and W consists of alternating A_0, A_1 wrappers with counters xi-6*5^(k-i-1), ending in A_1(xk-1,2). To see the digits explicitly, at V_1 the partial-clock residue d=0; at later V_i with remaining depth h the time is (2*5^h-2)/3 for even h (residue d=0) or (2*5^h-1)/3 for odd h (d=2), until depth zero. Substitution of these times in section 1 gives the word and the displayed counters. The row a=1 of [CounterCollision.md](CounterCollision.md) makes six returns (last even) with cost 410+60n and endpoint

    20 3^(n+8)20 3^(X-2) W.

Here X>=2. Write X_i=xi-6*5^(k-i-1) for 2<=i<k, X_1=x1-6*5^(k-2)-1, X_k=xk-1. The endpoint is a dirty stack with outer type 0 and counter N=n+8=20p-6, followed by type 0 at i=1, and type 0 for even i>=2 or type 1 for odd i>=3, with respective counters X_i. In the dirty induction the needed budgets at i>=2 are 3*5^(k-i-1) (and zero at i=k); i=1 requires 3*5^(k-2)+1; i=0 requires 3p+4. They follow by substituting r'=5r+3-2a and ell'=6r+3-2a in D. These are satisfied by the hypotheses. The final dirty event has r=(25p+29)/3 and ell'=10p+11. Applying the counter shifts in section 2 yields precisely the claimed endpoint. Summing 5j+6+r+1 gives 25p+5.

## 4. First collision: even depth

Set j=(10p-8)/3, n=6j. Again x0-3j+ell_j=1 and all preceding signed deficits suffice. At V_1 the residue d=3, at V_2 the time (2p-4)/3 has d=1, and subsequent times have alternating residues 0,2 as in section 3. In the depth-two case V_2 is the final wrapper. The first 5j returns end in

    3^n20 3 200 3^X 202 3^Y W,

where X=x1-6*5^(k-2)+1, and 202 is shorthand for the initial 201 countdown phase before the second decrement (i.e. literally 202); the third gap run starts Y=x2-6*5^(k-3) for k>=4, or Y=x2-1 for k=2. W is the remaining alternating dirty suffix. The next four odd outputs are

    3^(n+1)20 22 00 3^X 202 3^Y W
    3^(n+2)20 12 00 3^X 202 3^Y W
    3^(n+3)200 200 3^X 202 3^Y W
    3^(n+4)2121 3^X 201 3^Y W.

The fourth follows by the common scan/decoder, which reads the first 2 after 3^X then the 0 and decrements the next 2. The fifth uses F0 with second gap 3. For 0RE/1LB it is even and ends at

    20 3^N 2 3^(X-1)201 3^Y W,   N=n+7=20p-9.

The collision cost is 50n+10X+341 (1LB adds 2): first three countdowns 30n+135, fourth 10n+10X+113, fifth 10n+93. The common prefix normalization, for L=X-1>=1 and arbitrary suffix Z=201 3^Y W, gives

    20 3^N 2 3^L Z
    --4 returns--> 20 3^3 4 3^N 20 3^(L-1) Z
    --11 returns--> 20 3^14 20 3^(N-2)20 3^(L-1) Z.

Both endpoints even, no F0, combined cost 10N+1283. These are finite common prefix calculations, equivalently obtained by the signed lift and rows of CounterCollision. The final word is A_0(14,A_0(N-2,U)) with U the dirty stack of counters X_i defined in section 3, type 0 at i=1, type 1 at even i, type 0 at odd i>=3. Its sufficient budgets at each interior i are 3*5^(k-i-1), and zero at i=k. Its first event has r_U=(5p-1)/3 and even leading length 2p-1.

The synchronized two-active-wrapper lemma lifts the first odd step of U in 25 returns, cost 10N+4939, to 3^30 20 3^5 20 shift_(N-5)(S(U)). Row 5 of CounterCollision removes both wrappers in 16 further odd returns, cost 6866, giving 3^(N+44) S(U). The remaining U event is transmitted through that leading run, adding 10(N+44) per remaining return. Hence the final phase takes 41+r_U returns and costs 10N+11770+C_U+e_U+10(N+44)r_U. Its clean leading is N+44+2p-1=22p+34. Combining the shifts gives the stated endpoint. The four even intervals have lengths (50p-25)/3, 4, 11, (5p+122)/3, totaling (55p+142)/3.

## 5. Executable reproduction and scope

[post-clean.js](post-clean.js) implements the partial and dirty clocks and complete macro, including primitive costs. [test-post-clean.js](test-post-clean.js) compares endpoints, return counts, costs, and gate counts against the previous exact borrowed-counter driver, for depths 2..17, all eligible variants, interior counter slack 0,1,100 and last counter 1,2,6. All 792 comparisons passed in the available JS runtime, including threshold cases; local shell/Python failed before command execution. These diagnostics are not a replacement for the algebraic proof, and no Lean compilation is claimed.

This explains one genuinely occurring kind of clean-event counter depletion and provides a new accelerated transition, independent of the raw numerical sizes of the counters. The exact root recurrence still requires other collision residues and the variant-specific F0 outputs outside 0RE/1LB. The clean vector family includes known halting cylinders; neither this theorem nor the three-counter classification alone decides BB(6).
