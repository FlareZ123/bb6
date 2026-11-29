# H045: exact even-return inverse graph and aperiodicity obstruction

Machine `1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA`. The seed is (n,d,e)=(2,1,1) with section U(2n-e,2d). All reached states satisfy n>=2, e in {0,1}, n mod 3=1+e. The two fatal sets are d=n and d=n+3.

## Exact forward map

On regular low states 1<=d<n put A=3d+4; on high states d>=n+4 put A=3n+8+e. Write A=2^v q with q odd. Define E=(1-e+v) mod 2 (low) or E=(e+v) mod 2 (high). The next state (N,D,E) obeys 2N+7=3^(v+1)q+2E, with D=n-d-1 (low) or D=d-n-4 (high). Reset cases:

| condition | e=0 target | e=1 target |
|---|---|---|
| d=0 | (2,n+1,1) | (10,n-1,0) |
| d=n+1 | (2,3n+4,1) | (10,3n+3,0) |
| d=n+2 | (10,3n+4,0) | (2,3n+6,1) |

These are all cases. Every successful edge preserves validity and increases n+d by at least 3 (at least 4 for regular edges).

## Exact inverse

For a valid target (N,D,E), strip all powers of 3 from Z=2N+7-2E=3^r q, r>=1. Set W=2^(r-1)q. The regular candidates are:
- Low: 3d+4=W, n=d+D+1, e=(1+E+r-1) mod 2, d>0.
- High e=0: 3n+8=W, d=D+n+4, E=(r-1) mod 2.
- High e=1: 2(n+3)=W, r>=2, d=D+n+4, E=(r-1) mod 2; actual valuation v=r-2 and original odd factor is 3q.

Keep only exact integer solutions satisfying validity. The high e=0 candidate needs W mod 3=2, whereas high e=1 needs W mod 3=1. The low candidate needs W mod 3=1. Thus at most two regular predecessors. No regular predecessor exists when (N,E) is (2,1) or (10,0). Only those exceptional targets can arise from resets. Each has at most one zero and one near predecessor (near cases distinguished by D mod 3). The full graph consequently has indegree at most two. Height strictly decreases along every inverse edge, so reverse search for any fixed target terminates; this does not settle the infinite fatal sets.

## Aperiodicity (paper proof)

No infinite legal even-return orbit has an eventually periodic sequence of full branch labels (low/high with v and e, or exact reset case with e).

Write X=2n+8, Y=2d+5. On regular edges alpha=3^(v+2)/2^(v+1)>2. The affine low map has X'=alpha Y-(7/3)alpha+1+2E, Y'=X-Y. The high map has X'=alpha X-((8-2e)/3)alpha+1+2E, Y'=Y-X. Both linear matrices L=[[0,alpha],[1,-1]], H=[[alpha,0],[-1,1]] are over Z[1/2]. For a fixed nonempty periodic regular word let M be their product, T=sum(v+2), S=sum(v+1), det(M)=+/-3^T/2^S. Modulo 3 the first row of M is zero and the bottom-right entry is +/-1, so tr(M)=+/-1 mod 3.

Suppose integral states z_j repeat the word, z_(j+1)=M z_j+b. Their differences w_j obey w_(j+1)=M w_j. The integer determinant det(w_j,w_(j+1))=det(M)^j det(w_0,w_1) forces det(w_0,w_1)=0 because S>0. Strict height growth implies w_0!=0; nonsingularity yields w_1=lambda w_0 for nonzero rational lambda. Integrality of lambda^j w_0 for every j forces lambda to be an integer. Since 2^S M is an integer matrix, its eigenvalue 2^S lambda divides det(2^S M)=+/-2^S 3^T. Thus lambda=+/-3^h with 0<=h<=T. If 0<h<T then both eigenvalues of M are zero modulo 3 in Z[1/2], contradicting the trace. If h=T then |lambda|=3^T exceeds the infinity norm upper bound ||M||<=product alpha=3^T/2^S. Hence lambda=+/-1.

If the word contains L, ||M^2||_infinity < (product alpha)^2. To see strictness, suppose a nonzero vector attains equality through every factor of the repeated word (necessary for equality of the operator norm; the unit sphere is compact). Each factor's bottom row has absolute row sum <=2<alpha, hence equality forces the output's unique maximum absolute component to be its first coordinate. Any L not in the first position of the doubled word requires its input's second coordinate to have maximum absolute value to attain its own norm, a contradiction. But lambda=+/-1 implies the other eigenvalue has magnitude |det(M)|, so M^2 has an eigenvalue of magnitude (product alpha)^2. This contradicts the strict norm bound. A word consisting solely of H is also impossible indefinitely since Y decreases by X>=12 at every step.

If a periodic itinerary contains resets, consider two occurrences of a segment starting immediately after a fixed reset and ending at the source of the next reset, with the same regular word in between. The starting n,e are fixed by the reset label; height growth ensures the two initial Y values differ. Along this fixed regular word the derivative with respect to initial Y is M(0,1), which is (0,+/-1) modulo 3 (also true for the empty word). For a zero reset the final condition is Y=5, and for the two near resets it is Y-X=-1 or +1 respectively. The corresponding derivative is nonzero modulo 3, so at most one starting Y can satisfy the required condition. Contradiction.

This obstruction is exact for fixed full itineraries; it does not exclude an aperiodic infinite orbit or prove the seed avoids the fatal sets. The aperiodicity argument is a paper proof, not a Lean theorem.

## Source-facing proof and reproduction

The local Lean 4.36.0-rc2 kernel compiled the exact original H045 source chain and both new modules. The inverse module SHA-256 (decoded UTF-8) is da338745209a9e659e41be17d790c2b8331d3957c41d75645d9aa823b9a7844a; bridge SHA-256 is 26ee563bc05fbcd87db6e6875bf672126eee6f518c220c5958ba9b7e2b12fc6f. Coarse-core dependencies are from immutable artifact 15271118488. Decode the .lean.xz.b64 files with base64 -d | xz -d, extract H045Integer.tar.xz.b64 as a tar.xz, copy H045OddPhase.lean, and compile H045Macro, H045Sections, H045Boundary, H045Canonical, H045Recurrence, H045Prep, H045Integer, H045Return, H045OddPhase, H045EvenInverse, H045EvenBridge in this order, with LEAN_PATH containing the working directory and coarse-core.

Key accepted local declarations:
- H045Even.regular_iff_preds: [propext, Quot.sound]
- H045Even.factor_exists: [propext, Quot.sound]
- H045Even.edge_at_most_two and H045Even.edge_growth: [propext, Classical.choice, Quot.sound]
- H045Even.edge_path, H045Even.fatal_path, H045Even.never_iff_even_fatal_avoidance: [propext, Classical.choice, Quot.sound]
- H045Even.edge_total: [propext, Quot.sound]

The last equivalence states NeverHalts m iff every state reachable from (2,1,1) via Edge avoids fatal, under compatibility with the exact source machine. This is stronger than merely checking sample trajectories: totality of all nonfatal states, finite replay of every edge, and finite replay of every fatal state are proved. No community decision or global Cover decrement follows until the actual seed reachability premise is settled.
