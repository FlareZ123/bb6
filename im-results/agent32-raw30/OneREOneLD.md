# OneREOneLD: late first-hole and recursive exponential return

The saved 1LD discovery census (47467721478) had four unclassified rows (45,46,58,60). This pass resolves three at candidate level.

* Rows 45 and 46 query the sole unassigned F0 slot at 2110746 and 1411912 ordinary steps respectively. [OneREOneLDLate.py](OneREOneLDLate.py) reproduces these by direct exact zipper replay. The observed successive D0/blank-left, all-ones-right lengths are 5,20,60,162,434,1164,3106. For row45 epoch times 11,105,829,5877,41525,296445,2107637; for row46 11,89,617,4103,28193,199013,1408803. Thus a 200000-step scan is insufficient. These are finite query witnesses, not standalone Covers. Receiving source checker must verify the exact witnesses and weighted bound; use a conservative bound above 2110746 plus delay, e.g. 24000000.
* Row 60 `1RB0LD1RC---0RD1RE1LB1LF1LD1RE0RF1RA` has B1 missing. For q=C or E, S(q,k,R) has nearest-first left tape 1^(k+5)01110 and right R. Exact reset S(q,k,0R) -> S(C,0,0^k1R) takes 22+3k steps: 2-step entry to D, a sweep of k+4 three-step loops moving ones to right zeros, then an eight-step rebuild. A right one is consumed in one step, increasing k by one. Strong induction applies each smaller return once in ascending order to the k zeros, then consumes the one. The exact return S(q,k,0R) -> S(E,k+1,R) has cost c(k)=23+3k+sum_(j<k)c(j)=26*2^k-3. Authentic seed at step 53 is S(E,1,empty); using zero-padding equivalence gives arbitrary positive returns, hence no B1 query. The full model core in [Raw30OneREOneLDR60.lean](Raw30OneREOneLDR60.lean) compiled with Lean 4.36.0-rc2 against the copied exact run0 definitions (advance and prefixes: only propext, Quot.sound). Original-source bridge gate pending.
* Row58 remains unclassified: `1RB0RC1RC0LB0RD1RE1LB0RF1LD1RA---1LE`. No claim of full child closure.


## Row60 acceptance and remaining row58 exact conjecture (10:37 UTC)

Row60 original-source proof gate [47510169710](https://github.com/FlareZ123/bb6/actions/runs/47510169710) SUCCESS, pinned source d9de11ef6dc5bbee089d2c2f14227740a9468513. The `never` theorem is kernel accepted with standard axioms only.

Row58: table `1RB0RC1RC0LB0RD1RE1LB0RF1LD1RA---1LE` (F0 missing). No query observed through 20,000,000 moves, but the useful new finding is a specific two-family growing recurrence. Put P=0001111111; B(R) means B at blank left boundary, right nearest-first R. For arbitrary suffix Y and k>=1 define

- A(k,Y)=B(P^k 0^11 1^7 00 111 000 111 Y)
- H(k,Y)=B(P^k 0^11 1^7 0^6 111 0 111 Y).

Proposed exact identities:

- A(k,Y) -> H(k+1,Y) in 232k+526 steps.
- H(k,Y) -> A(k+1,0111Y) in 232k+504 steps.

Authentic seed step6739 is A(5,Y0) with Y0=011111110111111111110011111110001111111000111. Two-return cost 464k+1262. The two identities passed all 280 independent primitive tests (k=1..20, seven deliberately varied suffixes), but these tests are **not** a proof for arbitrary k. [OneREOneLDR58.py](OneREOneLDR58.py) reproduces the tests and authentic seed. For formal pumping: transition-slot trace comparison k=1 vs k=2 adds a 30-slot segment, three repeated pairs of 3- and 55-slot segments, and one 28-slot final segment (232 total). The repeated middle 55-slot insertion is HLIHLIGDDDCEGCFIHLIHLIHLIGCFJBFJBFJBFJBEGCFIHLIHLIGDDCE, slot letters A-L denoting A0,A1,B0,...,F1. This is a trace-alignment hint only; derive exact arbitrary-tail sweep kernels and compose them. The 1LD child has one remaining unbounded conjecture, not a fully classified child. Do not waste further scans rediscovering these returns.

## Receiving 1LD cut caveat

Of the original 73 residuals, 42 were finite query candidates, 27 block candidates and four manual unknowns. Two finite rows have **two holes** and must be split, not merely treated as a last-hole halt: row36 `1RB---1RC1RB0RD1RE1LB1LD1LD0RF---1RC` queries F0 at 64600; row48 `1RB---1RC1RB0RD1RE1LB1LD1LD1RF---0RC` queries F0 at 64312. Exact local replay confirms both. The 24 moving F0 fills of row36 have no A1 query through 200000; row48 F0=0LA or 1LA query A1 at 64313, other 22 have none through 200000. Do not treat absence of query as a certificate: run existing exact side-cycle, NGram and block deciders on the resulting 48 one-hole tables. Thus row58 is the last unclassified *original manual* row, not necessarily the last obligation after subdivision. Max original single-hole query <=144229, new late row45 >=2110746; bound 24000000 is conservative if all new split descendants check within it.
