# E0=25: ten residuals share a two-counter growth proof

**Status:** source-accepted exact all-time argument and complete E0=25 weighted Cover at 2374. The ten-machine certificate and all other capped residuals are included in [successful CI run 46325360998](https://github.com/FlareZ123/bb6/actions/runs/46325360998), artifact 15335888872 (66,826 split nodes, 1,356 capped rows). This Cover has been consumed by the locally kernel-checked [Live17 reducer](Raw34D1RDC1ZeroLELive17.lean). This is the Raw34 D1=1RD, C1=0LE branch. The ten IDs below were previously recorded as unsuccessful pump-search targets in the owning agent memory; this proof does not repeat the earlier FAR or pump search.

## Exact tables and certificate

Use repository action codes (0=unknown, 1=halt; for code 2+c, next state c%6, write 1 iff c>=12, right iff c%12>=6). Each table is [21,a,22,0,11,6,16,23,25,e,f,z] in A0,A1,...,F1 order. All ten have one hole B1. In the following table, `entry` is the ordinary move count from blank A to the specified gate at n=2. All words are written nearest-head first on both sides; the right word includes the scanned symbol. Omitted tails are blank.

| Census ID | a | e | f | z | entry | delta | left variant |
|---:|---:|---:|---:|---:|---:|---:|---|
| 17993 | 18 | 14 | 17 | 11 | 18 | 0 | yes |
| 18086 | 18 | 14 | 23 | 11 | 16 | 0 | no |
| 18023 | 4 | 18 | 17 | 8 | 20 | 4 | yes |
| 18024 | 16 | 18 | 17 | 8 | 20 | 2 | yes |
| 18026 | 23 | 18 | 17 | 8 | 20 | 0 | yes |
| 18108 | 4 | 18 | 23 | 8 | 18 | 4 | no |
| 18109 | 16 | 18 | 23 | 8 | 18 | 2 | no |
| 18111 | 23 | 18 | 23 | 8 | 18 | 0 | no |
| 17463 | 23 | 18 | 14 | 8 | 20 | 0 | yes |
| 17631 | 23 | 18 | 20 | 8 | 18 | 0 | no |

The IDs are from the fixed cap300 census in [C1ZeroLE-continuation.md](C1ZeroLE-continuation.md); the final E0=25 section has 1,356 rows at offsets 17033–18388 inclusive. The explicit tables, not the IDs, are the certificate identities.

Define type I by e=14 (two rows); type II by e=18 (eight rows). For every n>=1, the respective gate is

- I: G(n) = A([], 1^(2n) 01).
- II: G(n) = F(1, 1^(2n) 01).

The exact return from G(n) to G(n+1) uses
`2*n*n + (6+delta)*n + (left ? 9 : 7)` ordinary steps. Each step uses an assigned action, so the recurrence proves nonhalting for every compatible completion (all 25 assignments of B1), irrespective of the unassigned action. The ten cylinders are distinct, hence 250 physical completions; this count is **not** additive to the older overlapping union without an explicit disjointness audit.

## Proof by two-counter phases

Let F(j,r) denote F(1^j, 1^(2r) 0 1^j), with j>=1 and r>=0. The main phase is

    F(j,r) -> F(j+1,r-1), for r>=1,
    cost 4r+1+delta.

For type I, the initial A gate enters F(1,n) in two steps A1=1LE, E0=1RF. Type II starts there already.

**Right sweep setup.** Decode the common actions:
A0=1RB, B0=1RC, C0=0RD, C1=0LE, D0=1LC, D1=1RD, E0=1RF.
Type I F1=0RD directly produces D(0 1^j, 1^(2r-1) 0 1^j). Sweep D1 for 2r-1 steps. Type II F1=0RA first produces A(0 1^j, 1^(2r-1) 0 1^j). The possible A1 actions give three ways to reach the same D stop:
- a=23 (1RD): take A1, then D1 exactly 2r-2 times.
- a=16 (1LC): take A1, C0, then D1 exactly 2r-1 times.
- a=4 (0LC): take A1, C0, D0, C0, then D1 exactly 2r-1 times.

Thus all arrive at D(1^(2r-1) 0 1^j, 0 1^j) after 2r+delta moves from the initial F gate (delta=0,2,4 respectively; type I delta=0).

**Left sweep and refill.** D0 followed by C1 writes the initial 101 end-pattern while beginning a leftward traversal: more precisely D0 reaches C(1^(2r-2) 0 1^j, 1^(j+2)). C1 reaches E with scanned bit equal to the first symbol of 1^(2r-2) 0 1^j, and following right tail 0 1^(j+1). In type I E1=1LA and A1=1LE alternate, taking exactly 2r-2 left moves over ones and ending in E (the length is even); in type II E1=1LE takes that same number of moves directly. The resulting E configuration is E(1^j, 0 1^(2r-2) 0 1^(j+1)). E0 writes one and moves right into F, giving F(j+1,r-1). This part costs 2+(2r-2)+1=2r+1. No assumption about B1 occurs.

Applying the main phase n times gives F(n+1,0); the cost is sum_{r=1..n}(4r+1+delta)=2n^2+(3+delta)n.

**Final sweep.** Start F(j,0)=F(1^j,0 1^j). If f=17 (1LD), F0 followed by j+2 D1 moves reaches D(1^(2j+1),[]), in j+3 moves. If f=23 (1RD), F0 followed by j D1 moves reaches the same configuration in j+1 moves. The other two rows use f=14 (1LA) or f=20 (1RA), and a=23: after F0 and A1, respectively j+1 or j-1 D1 moves reach the identical D stop at the same respective costs. All formulas hold at j=1 too.

D0,C1 reach E(1^(2j-1),101). Type I takes 2j-1 alternating E1/A1 moves and stops at A([],1^(2j)01). Total final-sweep cost 3j+4 (left) or 3j+2 (right). Type II takes 2j E1 moves to reach E([],0 1^(2j)01) and then E0 reaches F(1,1^(2j)01). Total final-sweep cost 3j+6 (left) or 3j+4 (right).

Substitute j=n+1, add the main-phase cost and type I's two initial moves. Both types have the displayed exact quadratic period, which is positive for every n>=1. Since blank entry is to n=2, induction concatenates infinitely many finite assigned-action segments. Hence no compatible total machine can halt.

## Reproducibility and formal integration

The companion [check-e0-25-growth.mjs](check-e0-25-growth.mjs) uses an explicit integer-address tape, independently of the discovery zipper simulator. It tests the exact blank entry, 40 full returns, 225 interior (j,r) transitions, and 40 final transitions per table; 3,060 total. The finite check is a useful arithmetic/identity falsifier, **not** the justification of the unbounded quantifier; that is the phase argument above.

The shared phase is formalized in `Agent23C1ZeroLEE0Code25Ten.lean` using exact source sweeps and `never_of_growth`. The complete E0=25 generator incorporates it together with the other exact certificates, including row 17244, and passed the standard-axiom audit in the source gate above. No E0=25 residual remains for this Cover. The enclosing parent still has seventeen outstanding branches in Live17; this does not establish BB(6).
