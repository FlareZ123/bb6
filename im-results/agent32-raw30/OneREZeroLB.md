# OneRE ZeroLB exact residuals

Exact root E0=0LB, initial census 495073 nodes,24821 open,23641 NGram,1157 symmetric run/block. [Exact 23-row late list](OneREZeroLB-late.tsv) recovered by the existing discovery algorithms; 11 first queries, three translated cycles, nine hard literals R0..R8 in the order of type-zero rows. The side-cycle rows include entry, period, direction, boundary, for checked replay. A late multi-hole query is a split, not a terminal certificate.

## R2: doubly recursive return

Exact table `1RB1LD1RC0LD0RD1RE1LB0LA0LB0RF0RE---`, missing F1. Authentic step 50: B on blank at left boundary, right W(1), with W(n)=11(01)^n 0^6. Define P=01, Q=00, V(k)=1P^(k+1)0^6, R0=1100000. In [Raw30OneREZeroLBR2.lean](Raw30OneREZeroLBR2.lean), arbitrary-tail prepare B0(L,W(n)) -> B(Q^n11L,R0) costs 2n+15. It consists of a 2-step entry, a pair sweep costing 2n+3, and a 10-step base bridge. The auxiliary recursion B(Q^(k+1)L,R0) -> D(L,V(k)) has cost c(0)=30, c(k+1)=2c(k)+2k+20. For the successor, invoke c(k) with left tail QL, D0 bounce into B0(L,W(k+1)), prepare, invoke c(k) with left tail 11L, and use the exact D1/A1 2-step bridge. No finite range assumption. The section return B(blank,W(k+1)) -> B(blank,W(k+2)) costs 2(k+1)+18+c(k), by the same preparation/recursive bridge and final D0. This starts at 50 moves, then 50,102,206,414,... positive epochs. Every open-term finite bridge is literal reduction; Lean structural induction on k covers arbitrary L. Local copied-model Lean checks growth and seed; original-source wrapper accepted in [47314888263](https://github.com/FlareZ123/bb6/actions/runs/47314888263), source 7c233c78a4cc9bbb8ffad321bace8a545dbbc9f0.

## R5/R6/R7: a shared recursive binary-stack return

Exact tables (A1 unassigned): `1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0LB`, `1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0RB`, `1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0LC`. The only difference is F1. See [Raw30OneREZeroLBR567.lean](Raw30OneREZeroLBR567.lean). Write zipper B(L,R), with current bit included in L; P=10, Z=00, H=110, S(n,m)=0 P^n H P^m and T(m)=0 P^(m+1). The three variants have parameters (b,ell,e)=(0,8,1),(0,10,3),(1,10,11). For any finite untouched L, the exact auxiliary return is

    B(0 Z^(b+k) L, T(m)) -> B(L, S(b+k,m+2^k)),

with cost a(0,m)=8+(2+ell)(m+1)+e and a(k+1,m)=a(k,m)+(2(b+k)+7)+a(k,m+2^k)+2. The prepare return from B(L,S(n,m)), for head(L)=0 including empty, goes to B(0 Z^n 1 tail(L),T(m)) in 2n+7 moves. For the auxiliary base, C right-sweeps P into Z, a 7-step turnaround enters F, F left-sweeps Z into P at ell moves per pair, and an e-step variant-specific bridge returns B. The inductive step first invokes a(k,m) with tail 00L, prepares the resulting S word, invokes a(k,m+2^k) with tail 10L, then consumes 10 in two moves, appending one P block at the front of S. This proves all exponents, not a sampled trace.

Authentic seed times are 10,12,54, reaching B(1,S(b,s)) with s=0,0,1. From B(1,S(b+k,m)), the next exact return is B(1,S(b+k+1,m+2^(k+1))), costing 2+2(b+k+1)+7+a(k+1,m). Every return is positive and avoids A1. The source-independent local Lean kernel check of the exact zipper core passed with only propext and Quot.sound; original source wrapper acceptance pending. Five hard rows R0,R1,R3,R4,R8 remain after this candidate proof, plus the exhaustive child replay. No child Cover or global decrement claimed.
