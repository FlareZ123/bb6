# Multi-window dyadic packing of signed precision losses for #746

## Main theorem and status

For the unresolved exact machine `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`, consider a genuine even entry at level J, its first subsequent odd exit, r further consecutive odd level exits, and a fatal ending (directly fatal at the final odd child or fatal on the following even exit). Let V be the sum of the r additional odd valuations. **No same-level depth is charged.**

For any fixed gamma<1, on families with J→∞, V≤gamma J and r=O(J/sqrt(log₂ J log₂ log₂ J)), the following necessary inequality holds:

    J ≤ V log₂ 3 + (8 sqrt(2)+o(1)) r sqrt(log₂ J log₂ log₂ J) + o(J).       (MW)

In particular, for fixed gamma<1/log₂ 3, every fatal family with V≤gamma J satisfies

    r ≥ ((1-gamma log₂ 3)/(8 sqrt(2))-o(1)) J/sqrt(log₂ J log₂ log₂ J).

When V=o(J), the lower coefficient is 1/(8 sqrt(2)). This is an unbounded-factor improvement on the earlier adjacent-pair bound of order J/log J in [PrecisionLossPacking.md](PrecisionLossPacking.md). The same inequality holds for a successful closing even exit when r≥2 and J avoids the four sparse first-primary-restart families of [PrimaryRestartLevels.md](PrimaryRestartLevels.md). At exceptional J, add the closing depth n to the right side. The statement remains conditional on V; it is not an all-time bound on the actual blank-root orbit.

The signed source equations and terminal/return guards are already original-source accepted (see [DepthFreePrecision.md](DepthFreePrecision.md), CI 46406969667). The new multi-window count and asymptotic proof below are paper mathematics. [PrecisionWindowCongruence.lean](PrecisionWindowCongruence.lean) formalizes the arbitrary-length congruence and injectivity core; accepted by pinned [CI 46640623901](https://github.com/FlareZ123/bb6/actions/runs/46640623901) at f2bf935757813ce63da406520e0efd6ac52f60df (five declarations, standard axioms only). The accompanying [exact BigInt regression](precision_window_congruence.mjs) was executed in JavaScript: 7,113 prepared entries, 162,269 ordinary transitions, 2 primary restarts, 1,544,702 window identities, 3,628 high-loss starts, 33,128 high-loss windows, and 23,513 high-start windows with modulus at least U. Also 800 abstract signed-recurrence samples, explicitly not asserted to be source entries. No new root decision, Cover, or certified finite cutoff.

## 1. Signed source input and a high-loss persistence lemma

As in the accepted signed source proof, at a represented odd child put

    x_i=A_i C_i+b_i, A_i=2^a_i, v_i=2k_i+5,
    B_i=|b_i|+v_i, U=2L+5, M=2U+1,

where L is the final odd level of the proposed history. Let t_i be the outgoing valuation, s_i=3^(t_i+1), a_i*=2^(t_i+1), and d_i=k_(i+1)-k_i, so 1≤d_i≤t_i+2. We use the existing signed construction where A_i>B_i M. Its ordinary transition has W_i=2^w_i, w_i≥1 and the nonzero integer q_i=(b_i-v_i)/W_i, with exact formulas

    b_(i+1)=(s_i/a_i*)(v_i+q_i),
    g_i=A_i B_(i+1)/(s_i A_(i+1) B_i)
       =W_i (|v_i+q_i|+(a_i*/s_i)v_(i+1))/B_i.

The known bounds are g_i≤M, g_i≤1 on primary restart, and a secondary cancellation (which would interrupt represented propagation) requires A_i≤B_i s_i. Also

    g_i≤1+2U/|q_i|,

since B_i≥W_i|q_i|. In a represented chain with U≤2v_0, every v_i≥U/2. If g_i≥2 then |q_i|≤2U and the displayed exact formula gives g_i≤8 W_i; if g_i<2 then max(1,g_i)≤2≤W_i. Thus for every ordinary step,

    max(1,g_i)≤8 W_i,        g_i≥X≥2 ⇒ |q_i|≤4U/X.                    (1)

Suppose g_i≥X≥32, and v_i≥69. It is ordinary, and |q_i|≤U/8≤v_i/4. Hence

    b_(i+1) ≥ (3/4)(3/2)^(t_i+1) v_i > v_i+2t_i+4 ≥ v_(i+1).

The strict inequality at t_i=0 uses v_i>32 and is preserved when t_i increases by one (multiply the left side by 3/2 and add 2 to the right). Thus after any such large loss, b>v and q>0 persist throughout the remaining represented chain: a primary restart requires b=v, and in an ordinary step b_next≥(3/2)^(t+1)v>v+2t+4. Secondary cancellation likewise requires v+q=0, impossible on this positive suffix. This removes restarts as a loophole inside a window starting at a high loss; it does not assert their absence before that start.

## 2. Arbitrary-window exact congruence

For consecutive ordinary steps,

    a_i* W_(i+1) q_(i+1)
      = (s_i-a_i*)v_i+s_i q_i-2 a_i* d_i.                         (2)

Fix a window of h+1 represented steps indexed i=0,...,h for local notation, and let e_j=v_j-v_0=2 sum_(l<j)d_l. Iterating (2) over j=0,...,h-1 gives

    D_h q_h = C_h v_0 + S_h q_0 + E_h,                          (3)
    D_h = prod_(j<h) a_j* W_(j+1),    S_h=prod_(j<h)s_j.

All coefficients depend only on the tuple of valuations t_j, level increments d_j, and exponents w_(j+1) for j<h. For completeness, initialize (D,C,S,E)=(1,0,1,0), and update

    D_new=D a_j* W_(j+1),
    C_new=s_j C+(s_j-a_j*)D,
    S_new=s_j S,
    E_new=s_j E+D((s_j-a_j*)e_j-2a_j*d_j).

Multiplying (2) by D and substituting the preceding identity proves (3) by induction. D_h is a power of two. For h≥1, C_h is odd: C_1=s_0-a_0* is odd, and every later update multiplies its old odd value by odd s_j and adds an even term (D is even after the first step).

**Injectivity at fixed window data and q_0:** by (3), v_0 is determined modulo D_h, since C_h is invertible modulo D_h. In particular if D_h≥U there are at most two possible v_0 in [0,U] for each q_0 (the bound allows both endpoints if U=D_h). The strictly increasing source levels mean a given v_0 can occur at most once in the represented chain. This is the key additional leverage over adjacent-window difference bounds.

## 3. Finite packing lemma

Assume U≤2v_0, v_0≥69, and consider any represented prefix of p transitions. All bounds below use the same fixed final U, not a prefix-dependent one. Let K=ceil(log₂ U), let m≥2 be an integer block size, choose any integer T≥0, and a real threshold X≥32. Put

    Bmax=K+m(T+2),    P=(T+1)(T+2)Bmax.

Call a start exceptional if g_i≥X and for some 1≤h<m all h+1 represented steps i,...,i+h have t≤T, while

    prod_(j=1..h) max(1,g_(i+j)) ≥ 2^(K+3h).                    (4)

By Section 1 the whole window after its first high loss is ordinary, regardless of earlier restarts. It also satisfies the exponent cap w_(i+j)≤Bmax for 1≤j≤h. Indeed, b_(i+1)≤(3/2)^(T+1)(U+U/8)≤U 2^(T+2). Inductively b_(i+j)>v_(i+j) and q_(i+j)≤b_(i+j), so b_(i+j+1)≤2^(T+1)(U+b_(i+j))≤U 2^((j+1)(T+2)). Since W_(i+j)≤b_(i+j)-v_(i+j)≤b_(i+j), the cap follows. This argument bounds the exponent choices even if the entering signed b_i was large or negative. There is no assumption on the actual same-level depth at the first high loss.

By (1) and (4),

    D_h ≥ prod_(j=1..h) W_(i+j)
        ≥ 8^(-h) prod_(j=1..h) max(1,g_(i+j)) ≥ 2^K ≥ U.

For fixed h there are at most P^h choices for the ordered tuple determining (3): t_j has T+1 choices, d_j≤T+2, and w_(j+1) in [1,Bmax]. There are at most 2 floor(4U/X)≤8U/X possible nonzero signed q_i. Hence injectivity modulo D_h gives the explicit bound

    # exceptional starts ≤ (16U/X) sum_(h=1..m-1) P^h
                         ≤ (16U/X) m P^m.                       (5)

This counts across the entire represented prefix, not independent samples. It uses no assumption about the distribution of valuations, deficits, or normalized losses.

Partition the prefix into disjoint complete m-step blocks and a remainder. A complete block containing t>T is bad; their number is at most floor(V_p/(T+1)) where V_p is the prefix valuation sum. Among the others, a block either has no g≥X or has a first such high loss. If that first high loss does not begin an exceptional window, the product of all later normalized losses in the block is below 2^(K+3h), with h the number of remaining steps (trivially for h=0). The preceding losses are below X and the first high loss is at most M. Consequently the sum of log₂ max(1,g) on each such good block is at most

    m log₂ X + 2K+2+3m.

The bound uses log₂ M≤K+2. Each other block and the remainder costs at most m(K+2). Distinct exceptional complete blocks have distinct starts, so (5) bounds their number. We have proved the finite uniform estimate

    log₂ prod_(i<p) max(1,g_i)
      ≤ p[log₂ X+3+(2K+2)/m]
        + m(K+2)[1+floor(V_p/(T+1)) +16U m P^m/X].              (F)

This also covers p<m and all primary restarts. It is a bound only on a prefix that has actually been represented; no propagation beyond it is presupposed.

## 4. Choice of parameters and uniform asymptotic estimate

Let J→∞, V≤gamma J with gamma<1, and r=O(J/sqrt(log₂ J log₂ log₂ J)). The source level cap gives

    L≤J+log₂(J+2)+2+V+2r,

so U=Theta(J) and U≤2v_0 eventually (since v_0≥2J+5). Use K=ceil(log₂ U), ell=ceil(log₂(K+2)), and, for sufficiently large K,

    m=floor(sqrt(K/(8 ell))) ≥2,
    T=K^3,     X=2^(16 m ell).

Since m≤K, Bmax≤2K^4 and P≤8K^10 for K≥2. Thus log₂ P≤13 ell and m P^m≤2^(14 m ell). The exceptional-start bound is at most 16U 2^(-2 m ell). In (F), the contribution of high-valuation blocks is at most m(K+2)V/(T+1)=o(J), uniformly even for V=O(J). The exceptional-block contribution is at most 16U m(K+2)2^(-2 m ell)=o(J), since m ell grows on the order of sqrt(K ell), faster than log K. The remainder is o(J) too.

The main block coefficient has the explicit asymptotic

    16 m ell +3+(2K+2)/m = (8 sqrt(2)+o(1)) sqrt(K ell).

Hence uniformly over every represented prefix p≤r,

    log₂ prod_(i<p) max(1,g_i)
      ≤ (8 sqrt(2)+o(1)) p sqrt(log₂ J log₂ log₂ J)+o(J).       (P)

No optimization of constants is required for the unbounded-factor gain. The block size grows slowly; restricting to fixed-size windows would merely show o(J) normalized loss at the older J/log J scale.

## 5. Guard bootstrap and terminal consequences

The existing first-odd bounds give A_0≥2^J/(J+2)^2 and B_0≤4(J+2)^2. In every represented prefix,

    A_p/B_p=(A_0/B_0)/prod_(i<p)(s_i g_i).

Assume contrary to (MW) that for some delta>0 its right side excluding the additive o(J) is at most (1-delta)J along a subsequence. By (P) and sum_(i<p) log₂ s_i=(V_p+p)log₂ 3, the represented prefix has log₂(A_p/B_p)≥delta J-o(J). Thus A_p>B_p M, permitting the signed source construction at the next step. At a proposed secondary cancellation, the additional charge log₂ s_p can still be absorbed into the *full* valuation budget, because V_p+t_p≤V, so A_p>B_p s_p; cancellation is impossible. Induction constructs every represented step. At p=r the source-certified terminal guard excludes both direct fatality and adjacent-even fatality, contradiction. This proves (MW), including the explicit asymptotic lower bound by restricting to subsequences where r is on its stated scale (on larger subsequences the lower bound is automatic).

For successful closing even exits with r≥2 and J outside the sparse early-primary-restart set, the same bootstrap forces b_r>v_r by [PrimaryRestartLevels.md](PrimaryRestartLevels.md). The guarded successful-even resonance instead requires b_r=v_r, contradiction. For exceptional J and arbitrary successful even exit, either the precision budget is already consumed or the guard holds and the signed return lemma gives A_r≤2^n(2v_r), B_r=2v_r. Telescoping now gives (MW) with n added to its right side. No restrictions on any same-level depth have been imposed.

## 6. Reproduction and remaining question

Run `node precision_window_congruence.mjs` in this directory (default exhaustive prepared levels 32–112, 1,200 reproducibly seeded further samples through level 2,048, and maximum window span 12). It checks the original reset formula, the signed decomposition and each ordinary step, the arbitrary-window identity, parity and power-of-two modulus, high-loss positivity, exponent cap and product-modulus inequality. Abstract samples exercise large moduli independently of prepared-source reachability; the test does not estimate an asymptotic frequency.

The main remaining obstacle is **root control**, not another short-window bound. One still needs an all-time constraint that prohibits these long expensive odd segments, or a different exact proof of the authentic trajectory's terminal avoidance. The currently source-certified finite fatal-index cutoff remains 250,000; the earlier 500m-reset external exact simulation is not an all-time theorem. This new lower bound also does not constrain an indefinitely all-odd orbit by itself.
