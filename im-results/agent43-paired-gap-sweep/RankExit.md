# A well-founded rank for finite left excursions (RA, LB, RD)

Paper proof with a complete Lean formalization in [PairedGapRank.lean](PairedGapRank.lean), source 0c4822b and [accepted full-source audit 47451950439](https://github.com/FlareZ123/bb6/actions/runs/47451950439). This result is independent of the false unrestricted section invariant. It proves finite return-or-halt for an individual left excursion, not nonhalting of the authentic blank orbit.

Use nearest-first words, X=01, J=10101, K=01011, and the same machine/RightExit conventions as LinearExit.md. Define d([])=0, d(01W)=d(W), and otherwise d(bW)=1+d(W). Explicit trailing zeros may be kept; do not identify lists in the definition. Directly:
- d(1W)=1+d(W), d(XW)=d(W), d(JW)=1+d(W), d(KW)=1+d(W).
- d(W)-1 <= d(0W) <= d(W)+1 and d(00W)>=d(W) (split on W=[] or its first bit). Thus d(100W)>=1+d(W).

**Claim.** For every finite W, a B left excursion on W either halts in finitely many steps uniformly in the exterior right word R, or has a finite RightExit to p in {A,B,C} with output U. If p=A or B then U begins 1; if p=C then U begins X. In every return d(U)<=d(W). The exterior is not inspected in the construction.

Proof: strong induction on the lexicographic pair (d(W), length(W)). Use the following exhaustive prefix reductions, which follow directly from the primitive machine transitions:
- [] or [0] -> C,X (3 steps); [1] or [1,0] -> A,1X for RA, B,1X for RD (5), A,1XXX for LB (17).
- [101] or [1010] -> C,K (19).
- 00T -> C,XT (3); 11T -> B,10T (3).
- 100T -> A,101T for RA, B,101T for RD (5); LB instead makes three left moves to B on T with right continuation 110.
- 1011T -> undefined F1, after three defined steps.
- 10100T -> C,KT (19).
- XT -> two left moves to B on T with right continuation X.
- JT -> five left moves to B on T with right continuation 00110.

All direct returns satisfy the shape and rank assertion by the elementary inequalities above. In particular d(10T)<=2+d(T)=d(11T). The shorter explicit suffixes in the first two bullets represent implicit blank extension. The remaining cases require the following finite right-prefix scan estimates.

In a shaped configuration of rank e=d(U), A0 prepends 1 and goes B; A1 prepends 0 and goes C, decreasing rank by one since U starts 1; C0 prepends 1 and goes A. B1 on U=1T returns B,10T (three moves), increasing rank by at most one. B0 calls the B excursion on 0U, of rank e-1. C1 makes one left move to B(U), then, following its exit, scans the written zero. A call to an already established B excursion can either return with the asserted shape and rank or halt, in which case the whole scan halts. All scan bounds below refer to the rank of B-excursion inputs, not merely the maximum rank of intermediate configurations.

The following table gives output rank bound and upper bound on the rank of every oracle call, for an arbitrary shaped starting configuration:
| right prefix | output bound | oracle call bound |
|---|---:|---:|
| 0 | e+1 | e-1 |
| 00 | e+2 | e |
| 10 | e+2 | e |
| 010 | e+1 | e-1 |
| 110 | e+1 | e |
| X=01 | e | e-1 |

Here e-1 is used only when a call is actually made (so e>=1). Derivation, in dependency order:
* 0: the primitive A0/C0 cases add one; B0 calls rank e-1.
* 00: A0 then B0 calls rank e, B0 then 0 has rank at most e, C0 then A0 adds two.
* 10: A1 then C0 has unchanged rank; B1 then B0 calls rank at most e; C1 calls B(U) at rank e, then scans 00, using at most rank e and output e+2.
* 010: from A, A0 followed by B1 returns B on 1XT when U=1T, hence unchanged rank, then B0 calls rank e-1. From B, B0 calls rank e-1, then scans 10 with output at most e+1 and calls at most e-1. From C, C0,A1,C0 adds one without calls.
* 110: from A, A1 reduces rank by one, then C1 calls B on this smaller rank and scans 00; output at most e+1 and calls at most e-1. From B, two B1 moves return B on 100T where U=1T, then B0 encounters X00T and directly returns C on XXT in seven moves. (No oracle needed; d(XXT)=d(T).) From C, C1 calls B(U) of rank e then scans 010, producing at most e+1 and calls at most e-1.
* X: from A, A0 then B1 has unchanged rank as above; from C, C0 then A1 has unchanged rank. From B, B0 calls rank e-1, then scans 1: A1 decreases rank; B1 increases it by at most one; C1 calls rank <= e-1 then scans 0 with output at most e. All calls strictly below e.

Every bound follows by the listed finite composition, preserving the shape after each returned scan; if an oracle halts, the prefix computation gives a finite halt instead. This establishes the scan estimates whenever the required lower-rank oracle calls are available.

For the X-wrapper at induction pair (r,l), the inner call has rank r and length l-2, so induction gives its result. If it returns, its rank e<=r, and the X scan calls ranks <=e-1<r and returns rank <=r. For the J-wrapper, its inner call has rank r-1. If it returns at rank e<=r-1, scan 00110 as follows: from C the direct 15-move return prepends K and raises rank by one; from A the initial A0 then B0 calls rank e and returns rank <=e, followed by 110; from B the first B0 calls rank e-1, then 0 raises by at most one, then 110. Thus all oracle ranks <=r-1 and final rank <=r. For LB's 100 wrapper the inner call has rank <=r-1, and its 110 continuation calls ranks <=r-1 and returns rank <=r. This completes the lexicographic induction.

**Implication.** For these variants, an infinite run cannot remain forever inside a single such finite B excursion. All remaining undecided dynamics lie in the iteration of finite return/section maps or a finite halt. In particular increasing the numerical depth of a single excursion is not necessary to establish its qualitative termination. The rank is a count of deviations from greedy alternating pairs, not total tape length; it is nonincreasing under the B exit, despite enormous length expansion. This does not imply nonincreasing rank across whole sections (section entry and normalization can change rank), and it does not rule out F1 on an authentic seed. A machine-level proof still needs to characterize the actually reachable section orbit.

## Extension to finite right scans

[PairedGapRankScan.lean](PairedGapRankScan.lean), db8922f, extends the formal result to any finite right prefix P, from any shaped A/B/C configuration. The scan halts uniformly or completes with output rank at most d(U)+|P|; combined with rankExit_all, rankExit_scan_all gives a complete arbitrary B launch and finite right scan, with output rank at most d(W)+|P|. Local exact-source harness: both theorems use only propext and Quot.sound. Full-source audit 47452110910 dispatched; check its final conclusion before using as independently accepted.

The qualitative right-frontier map is therefore defined on shaped configurations with blank right, with a separate halt outcome. One scan of a blank symbol is always finite-or-halt. Iterating this map is a useful alternative to section closure, since it is defined on all finite inputs and does not require the false unrestricted RD grammar. The proof obligation for actual seeds is now avoidance of the halt outcome under the map, not termination of internal recursion. To derive a formal spatial frontier theorem one must additionally track displacement or the first-exit property; run equalities in RankScan alone do not record displacement. Do not equate this with a proof of nonhalting.
