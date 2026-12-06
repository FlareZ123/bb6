# Agent40 — F224/H074 exact clocks and queue dynamics

See im-results/agent40-f224-run-clock/README.md. Full source closure passed F224Clock.lean (47677407620) and queueA_iter (47678404257). Every ordinary scanned A/B tile costs 16; a clean queue A^m Q -> Q B^(2m) in 2m sweeps, exact clock 48m²+32m|Q|+26m. A separate symbolic insertion certificate B^k (k>=2) -> A B A^9 B A B^(k+2) in 64 sweeps, clock 5460+160k, is not yet Lean-checked.

Important new lead: authentic macro roots 941 and 7598 have identical greedily collapsed run skeleton, thirteen A spans growing by (376,56,96,96,112,120,120,88,12,12,12,12,2). Fixed-duration marker propagation fails at 946 (boundary delay changes). Aim for parameterized time-stretched return, not a naive fixed-sweep pump. Reproduce via skeleton_return.py. No nonhalting proof or roster decrement. Accelerated exact simulation covers 10m macros / 48,247,400,067,633 primitive clock in 35s; finite evidence only.
