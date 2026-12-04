# OneRE ZeroLB exact residuals

Exact root E0=0LB, initial census 495073 nodes,24821 open,23641 NGram,1157 symmetric run/block. [Exact 23-row late list](OneREZeroLB-late.tsv) recovered by the existing discovery algorithms; 11 first queries, three translated cycles, nine hard literals R0..R8 in the order of type-zero rows. The side-cycle rows include entry, period, direction, boundary, for checked replay. A late multi-hole query is a split, not a terminal certificate.

## R2: doubly recursive return

Exact table `1RB1LD1RC0LD0RD1RE1LB0LA0LB0RF0RE---`, missing F1. Authentic step 50: B on blank at left boundary, right W(1), with W(n)=11(01)^n 0^6. Define P=01, Q=00, V(k)=1P^(k+1)0^6, R0=1100000. In [Raw30OneREZeroLBR2.lean](Raw30OneREZeroLBR2.lean), arbitrary-tail prepare B0(L,W(n)) -> B(Q^n11L,R0) costs 2n+15. It consists of a 2-step entry, a pair sweep costing 2n+3, and a 10-step base bridge. The auxiliary recursion B(Q^(k+1)L,R0) -> D(L,V(k)) has cost c(0)=30, c(k+1)=2c(k)+2k+20. For the successor, invoke c(k) with left tail QL, D0 bounce into B0(L,W(k+1)), prepare, invoke c(k) with left tail 11L, and use the exact D1/A1 2-step bridge. No finite range assumption. The section return B(blank,W(k+1)) -> B(blank,W(k+2)) costs 2(k+1)+18+c(k), by the same preparation/recursive bridge and final D0. This starts at 50 moves, then 50,102,206,414,... positive epochs. Every open-term finite bridge is literal reduction; Lean structural induction on k covers arbitrary L. Local copied-model Lean checks growth and seed; original-source wrapper pending.

Other eight hard literals remain open until an accepted certificate is produced. No child Cover or global decrement claimed.
