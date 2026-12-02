# Asymptotic charge dichotomy for ultimately periodic grouped inputs

**Paper theorem (not yet Lean formalized).** The total charge gives a precise scalar characterization of whether an ultimately periodic grouped transducer tower develops a permanently silent level. It does not show which case the authentic G16 tower occupies.

Use the relaxed mass domain (all entries >=3) and A from ChargeGrowth.md. Let P_k be a fixed finite seed followed by the first k entries of an infinite ultimately periodic mass stream, with positive average input mass mu. For each d let W_d be the increasing prefix limit of T^d(P_k). This limit is a finite or infinite word because grouped transduction preserves prefixes, by run_append. Call d a silent level if W_d is infinite but W_(d+1) is finite. Then exactly one of the following holds:

1. There is a first silent level d. The extinction depths of all P_k are uniformly bounded. There exist N,L>0 with

       A(P_(k+L))-A(P_k) = 2^(d+1) * mu * L   for every k>=N,

   and thus A(P_k)/k -> 2^(d+1)*mu. The rational product mu*L is an integer; choose L a multiple of the original input period. The charge is ultimately affine on finitely many residue classes. The same holds for the authentic F(k)=A(P_k)+62, if its tower has a silent level, with mu=64.
2. There is no silent level. Every W_d is infinite and ultimately periodic, the extinction depths of P_k tend to infinity, and

       lim_(k->infinity) A(P_k)/k = +infinity.

   In particular the charge is not O(k) on any unbounded subsequence. For every fixed d, a constant C_d exists such that

       A(P_k) >= 2^d * (mu*k - C_d).

No asymptotic randomness assumption is used.

## Proof

A grouped input word with entries at most U has a terminal state bounded by U+3 if it starts at zero: the even/odd equations imply x' <= (x+U+3)/2. For an ultimately periodic infinite input, the pair of current state and input phase is a finite-state deterministic system, and eventually cycles. If the cycle has an even branch then successive even emissions have bounded gaps; the pending accumulator resets at every even branch, so it too is eventually periodic. The emitted word is infinite and ultimately periodic. If the cycle consists only of odd branches, after a finite number of outputs the word stops emitting forever. This proves by induction that every infinite W_d before a first silent level is ultimately periodic, with bounded state and pending for each transfer that emits infinitely often.

Write M_i(k)=sum T^i(P_k), and (x_i,b_i) for its terminal state and pending output. Exact flux gives

    M_i(k) - M_(i+1)(k) = x_i+b_i.

The total charge dominates the mass for any finite relaxed word: A(P)=sum 2^i(x_i+2b_i) >= sum(x_i+b_i)=sum P, since the iterates eventually extinguish. By splitting the weighted sum at level d,

    A(P_k) >= 2^d A(T^d(P_k)) >= 2^d M_d(k).

If W_d is infinite, every earlier level emits infinitely often; its x_i,b_i are uniformly bounded in k. Thus M_d(k)=mu*k+O_d(1), proving the displayed lower bound. If every W_d is infinite, choose d arbitrarily large, so liminf A(P_k)/k >=2^d*mu for all d. The same prefix-limit argument gives D(k)>d eventually for each d. This proves case 2.

If d is the first silent level, W_(d+1) is finite and T^(d+1)(P_k) is eventually exactly that fixed word. All higher words and charges then stabilize, and the extinction depths are bounded because the fixed finite word extinguishes. At the silent level, x_d is bounded (its input is ultimately periodic), while

    b_d = M_d - M_(d+1) - x_d,
    x_d+2b_d = 2M_d - 2M_(d+1) - x_d.

For sufficiently large k the first d grouped transfers have bounded x_i,b_i. Their combined state (plus the original input phase and x_d) evolves deterministically upon each new root input. Indeed appending one group causes at most one emitted extra group per lift, and either coalesces or propagates one scalar, so the update to this finite tuple is independent of anything above d. The b_d accumulator need not be included because no further output occurs at level d and x_d's update never depends on b_d. The finite tuple is eventually periodic with some period L. Flux and input periodicity then give M_d(k+L)-M_d(k)=mu*L. All other charge terms and x_d repeat, yielding exactly the affine difference claimed in case 1. This also proves the stated limit. No third case is possible: either some W_j first becomes finite (j>=1, since the original stream is infinite), or all W_j are infinite.

## Consequences for research

- A proof of any linear upper bound along an unbounded subsequence forces a silent level. If liminf A(P_k)/k <= C, its first silent index d must satisfy 2^(d+1)*mu <= C. Conversely, establishing that there is no silent level through d proves the explicit asymptotic lower bound at depth d+1, regardless of earlier hypothetical hits.
- Eventual silence is a finite-state fact, not a statistical fit to slopes. Under a genuine periodic return of the bounded lower state tuple and absence of even output at the terminal level, all future group words above it are constant. If all relevant heads up to this finite plateau are safe, this is an all-time safety certificate. Equivalently, check the finite transient and all residue classes of the eventual affine F progression. This is a new scalar growth characterization of the existing all-odd trap strategy, not a proof of a new trap.
- The authentic root [25,18,75] followed by constant 64 still has no proved silent level or all-depth absence thereof. Existing computed levels supply evidence only.
- Synthetic example (not a G16 root): [131] followed by 64^k. The first grouped step is odd and yields state 67. Every appended 64 then has odd combined input 131 and returns state 67; no output ever appears. A=2*(131+64*k)-67=195+128*k and F=A+62=257+128*k, always odd >1. This is case 1 with d=0. It illustrates the exact affine slope 128 and why a permanently silent tower can be recognized by finite-state arithmetic.

The important unresolved issue is the real G16 tower's relation between large-exponent power avoidance and the endlessly changing lower periodic drivers. A linear-growth proof would finish that branch by forcing a finite terminal layer; a superlinear-growth proof alone would not exclude powers. This result is independent of a kernel verification of the quantitative monotonicity module, using only exact grouped flux and finite periodicity.
