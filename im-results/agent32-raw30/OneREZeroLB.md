# OneRE ZeroLB exact residuals

Exact root E0=0LB, initial census 495073 nodes,24821 open,23641 NGram,1157 symmetric run/block. [Exact 23-row late list](OneREZeroLB-late.tsv) recovered by the existing discovery algorithms; 11 first queries, three translated cycles, nine hard literals R0..R8 in the order of type-zero rows. The side-cycle rows include entry, period, direction, boundary, for checked replay. A late multi-hole query is a split, not a terminal certificate.


## R1: four-phase affine packet growth (source accepted)

Exact literal `1RB0LE1RC1LA0RD1RE1LB---0LB1RF1LB0RC`, only D1 unassigned. [Raw30OneREZeroLBR1.lean](Raw30OneREZeroLBR1.lean) proves an arbitrary-tail four-phase recurrence using the existing SweepPumping interface. Write P=0011111, Q=0110111, I=011111 and J=I0. In the nearest-first head-inclusive left zipper, H(n,R) is state B with empty left list and right list P^(n+1) 0 R. The four suffixes after the distinguished 0 are s1=0100, s2=01111110, s3=01110, s4=011111110.

The forward transfer is 10+9n primitive moves, yielding C with left 0 Q^(n+1) 1 and right R. The reverse transfer is 13n+28 moves, restoring H(n,R) from A with left 11 Q^n 1 and right 10 R. Each transfer is an arbitrary-tail finite kernel plus induction on the repeated packet. Between them the four finite bridges (20,34,28,32 moves) yield the following exact positive H-returns for every finite untouched tail T:

| Input | Output | Cost |
|---|---|---:|
| H(n,s1 T) | H(n,s2 T) | 22n+58 |
| H(n,s2 T) | H(n+1,s3 T) | 22n+72 |
| H(n+1,s3 T) | H(n+1,s4 T) | 22(n+1)+66 |
| H(n+1,s4 T) | H(n+2,s1 11 T) | 22(n+1)+70 |

Consequently H(n,s1 T) returns to H(n+2,s1 11 T) in 88n+310 moves. The blank computation reaches H(0,s1 10) at step 86. Thus the exact family H(2k,s1 (11)^k 10) grows forever at cost 176k+310 per epoch. Every finite transition in the kernels is checked by reduction, including symbolic tail variables; the arbitrary-count statements use the repository's existing sweep induction rather than a bounded sample. Local Lean 4.36.0-rc2 accepted seed and growth against verbatim copied zipper primitives and sweep theorems with only propext and Quot.sound. The original-source `never` adapter passed [47403052182](https://github.com/FlareZ123/bb6/actions/runs/47403052182) at 3d50c01c9a4828d92dcded18bcee61e7ff904fce; not yet a parent Cover. This proof targets the D1-hole literal and all 25 compatible completions.

## R2: doubly recursive return

Exact table `1RB1LD1RC0LD0RD1RE1LB0LA0LB0RF0RE---`, missing F1. Authentic step 50: B on blank at left boundary, right W(1), with W(n)=11(01)^n 0^6. Define P=01, Q=00, V(k)=1P^(k+1)0^6, R0=1100000. In [Raw30OneREZeroLBR2.lean](Raw30OneREZeroLBR2.lean), arbitrary-tail prepare B0(L,W(n)) -> B(Q^n11L,R0) costs 2n+15. It consists of a 2-step entry, a pair sweep costing 2n+3, and a 10-step base bridge. The auxiliary recursion B(Q^(k+1)L,R0) -> D(L,V(k)) has cost c(0)=30, c(k+1)=2c(k)+2k+20. For the successor, invoke c(k) with left tail QL, D0 bounce into B0(L,W(k+1)), prepare, invoke c(k) with left tail 11L, and use the exact D1/A1 2-step bridge. No finite range assumption. The section return B(blank,W(k+1)) -> B(blank,W(k+2)) costs 2(k+1)+18+c(k), by the same preparation/recursive bridge and final D0. This starts at 50 moves, then 50,102,206,414,... positive epochs. Every open-term finite bridge is literal reduction; Lean structural induction on k covers arbitrary L. Local copied-model Lean checks growth and seed; original-source wrapper accepted in [47314888263](https://github.com/FlareZ123/bb6/actions/runs/47314888263), source 7c233c78a4cc9bbb8ffad321bace8a545dbbc9f0.

## R5/R6/R7: a shared recursive binary-stack return

Exact tables (A1 unassigned): `1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0LB`, `1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0RB`, `1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0LC`. The only difference is F1. See [Raw30OneREZeroLBR567.lean](Raw30OneREZeroLBR567.lean). Write zipper B(L,R), with current bit included in L; P=10, Z=00, H=110, S(n,m)=0 P^n H P^m and T(m)=0 P^(m+1). The three variants have parameters (b,ell,e)=(0,8,1),(0,10,3),(1,10,11). For any finite untouched L, the exact auxiliary return is

    B(0 Z^(b+k) L, T(m)) -> B(L, S(b+k,m+2^k)),

with cost a(0,m)=8+(2+ell)(m+1)+e and a(k+1,m)=a(k,m)+(2(b+k)+7)+a(k,m+2^k)+2. The prepare return from B(L,S(n,m)), for head(L)=0 including empty, goes to B(0 Z^n 1 tail(L),T(m)) in 2n+7 moves. For the auxiliary base, C right-sweeps P into Z, a 7-step turnaround enters F, F left-sweeps Z into P at ell moves per pair, and an e-step variant-specific bridge returns B. The inductive step first invokes a(k,m) with tail 00L, prepares the resulting S word, invokes a(k,m+2^k) with tail 10L, then consumes 10 in two moves, appending one P block at the front of S. This proves all exponents, not a sampled trace.

Authentic seed times are 10,12,54, reaching B(1,S(b,s)) with s=0,0,1. From B(1,S(b+k,m)), the next exact return is B(1,S(b+k+1,m+2^(k+1))), costing 2+2(b+k+1)+7+a(k+1,m). Every return is positive and avoids A1. The source-independent local Lean kernel check of the exact zipper core passed with only propext and Quot.sound; original source wrapper acceptance pending. R0 requires a first-query split; R1 has the affine packet proof above; R3 and R4 are source accepted; R8 has the new local all-word proof below, plus the exhaustive child replay. No child Cover or global decrement claimed.

## R0: exact late F0 query (local kernel; source bridge queued)

Literal `1RB1LF1RC0LA0RD1RE1LB0LB0LB1LE---1LB` does **not** stay indefinitely in the partial table. For the zipper section A(a,b) = B([], 0 1^a (011)^b 00), the three-step scan transfers 1s to the left, and the E sweep returns A(a+5,b) from A(a,b+1) in 4a+10 steps. With b=0, a three-one block sweep produces 110 packets. Thus:
- A(3n,0) -> A(3,n), cost 12n+15, n>0;
- A(3n+1,0) -> A(4,n), cost 12n+21;
- A(3n+2,0) -> F([], 10 (110)^(n+1) 0), cost 12n+17; F0 is undefined.
- A(a,b) -> A(a+5b,0), cost b(4a+10)+10b(b-1), a>0.

The authentic seed is A(4,0) at step 19. At zero packet count the unary sizes are 4,9,18,33,58,99,168,283,474,793,1324,2209,3684,6143. The last A(6143,0) is reached at 23,603,770. The following F0 query is at **23,628,351** live steps, with right word 10 (110)^2048 0. No direct replay of that prefix is needed. The kernel-checked local macro proof uses universal list-tail equalities and exact arithmetic, not finite regression inference. The source-connected theorem `query` is queued for verification; it yields a common live prefix and read slot for every compatible completion. Filling F0 with a halt closes the immediate halter; 24 moving completions remain to be covered. R0 must be spliced as a split, not labelled nonhalting or treated as a finished leaf. R1 is source accepted; R3/R4 are source accepted; R8 has a locally checked all-word proof below. 

## R3 and R4: finite-suffix affine packet sweeps (source accepted)

Both have explicit positive-time returns of an infinite family, not a sampled affine fit. In R3, table `1RB---1RC0LE0RD1RE1LB0RF0LB1RD0RA0LB` (A1 hole), define P=001111, Q=011111 and H(n,S)=B([],P^(n+1)S). The exact entry/forward/return kernels are 10 moves, 18 per packet, 14 per packet, and 13 moves. After a bridge of cost t on one Q with an arbitrary untouched left list, the remaining n packets transfer back; total hop 32n+t+23. The 13 suffix phases of [Raw30OneREZeroLBR3.lean](Raw30OneREZeroLBR3.lean) add 11 P packets, with epoch H(n,S0) -> H(n+11,S0) in 416n+3320 moves. S0=00001111110; exact blank seed 136 at H(0,S0). Hence cost 4576k+3320 for family H(11k,S0).

R4, table `1RB0RF1RC0LE0RD1RE1LB---0LB1RF1LB1RA` (D1 hole), uses P0=001111, P=0011111, Q0=011111, Q=0111111. H(n,S)=B([],P0 P^(n+1) S). Entry 8, forward 7 per packet, back 17 per packet, finish 31. The eleven suffix phases have arbitrary-left-tail bridges consuming zero or one Q. The return is H(n,S0) -> H(n+5,S0) in 264n+1324 moves; S0=110, blank seed 1110 at H(4,S0). The family H(4+5k,S0) has epoch cost 1320k+2380. See [Raw30OneREZeroLBR4.lean](Raw30OneREZeroLBR4.lean).

Both local exact copied-model Lean 4.36.0-rc2 seed and growth checks succeeded (standard axioms only); the original-source wrappers both passed at source 1c9c09b5a3494b442c9f19fe846882c82ab29009 in [47404542395](https://github.com/FlareZ123/bb6/actions/runs/47404542395) and [47404551729](https://github.com/FlareZ123/bb6/actions/runs/47404551729). Together these two additional source-accepted certificates cover 50 disjoint physical completions. No parent Cover claimed. R8 has the new local all-word proof below, while R0 requires complete first-query split and the 14 other late finite witnesses need replay.

## R8: paired binary carry with growing independent prefix (local kernel; source gate queued)

Exact table `1RB0LA1RC1LF0RD1RE1LB1RA0LB0RB---1LD`, F0 hole. [Raw30OneREZeroLBR8.lean](Raw30OneREZeroLBR8.lean) gives an arbitrary-word inductive proof. Define P=0001, header=0000000001, H(n,R)=A([],header P^n R), pair=01. Encode a little-endian bit word w by false->0000, true->0101, final explicit zero, calling the result enc(w). Let inc be standard little-endian carry, with inc([])=[true]. For every n and every finite bit word w, the two halves are exact:

    H(n, 01 enc(w)) -> H(n, 0000 enc(inc(w)))   cost 20n+67+c(w,5)
    H(n, 0000 enc(w)) -> H(n+1, 01 enc(w))     cost 20n+88

where c([],m)=c(false::w,m)=m+28 and c(true::w,m)=20+c(w,m+4). Thus from the authentic seed at step68 with n=0,w=[], the positive full epoch increments both n and the encoded binary number. Total cost 40n+155+c(w,5). The word induction uses the exact ten-move arbitrary-tail carry kernel, D(10L,01R)->D(1011L,R), a 25-step turnaround with a separate implicit-blank base case, and the unary zero-writing A sweep. It does not depend on observed digit lengths. The shared 4-step right and 16-step left block sweep kernels handle arbitrary n; the 31-step second-half kernel handles the carry result.

Local Lean 4.36.0-rc2 accepted seed and growth against verbatim copied zipper primitives with no nonstandard axioms. The original source wrapper is submitted to the existing manual dispatcher. All eight nonhalting dynamical rows R1..R8 now have local universal proofs; R0 has the late query and requires an exhaustive 24-move completion split. No full child/global Cover yet.
