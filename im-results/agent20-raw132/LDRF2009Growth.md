# Raw132 LD/RF residual 2009: four-phase exact growth

Table `1RB0LA1RC1LA0RD1RD0RE---1LD1RF0LB1RA`, with D1 unassigned.

Use the nearest-first zipper (scanned bit is first in left list), and abbreviate Z(k)=0^k 1. The boundary family is A([],P M^n T_j) for n>=1, j=0,1,2,3, where

- P=Z(11)Z(14)
- M=Z(14)Z(9)Z(5) (31 bits)
- T0=Z(2)Z(3)Z(2)0
- T1=Z(4)Z(10)Z(2)0
- T2=Z(14)Z(2)Z(2)0
- T3=Z(14)Z(9)Z(4)Z(5)Z(2)0

The terminal explicit zero matters for exact list equality. Blank entry reaches n=1,j=0 at 3144 primitive steps.

Let f=110011110, c=1111101111111110111111111111110, b=11111111111111011111 and r=Z(6). The fixed microcomputations for arbitrary opaque left/right tails L,R are:

- A([],P R) -> F(f b,R), 181
- F(f L,M R) -> F(f c L,R), 221
- A(c L,r R) -> A(L,r M R), 115
- A(b,r R) -> A([],P R), 48
- F(f L,T_j) -> A(L,r T_(j+1)), 193,217,501 steps for j=0,1,2, respectively
- F(f L,T3) -> A(L,r M T0), 387

All these identities are exact symbolic finite executions, with no inspection of the opaque tails. Push n blocks, execute the terminal rule, pop n blocks, finish. This proves the four transitions with costs 422+336n,446+336n,730+336n,616+336n. The last adds one M block. Thus each cycle takes 2214+1344n primitive steps and increases n, with no D1 query.

Lean source: `Raw132LDRF2009.lean` (ad467179577e4891062f666312cf8d682d6eb1ef). Shared gate 46264092442 queued. The 3144-step entry is exact computation, and the block pumping is arbitrary-n induction using SweepPumping, not finite extrapolation. Kernel acceptance remains pending.

Together with the seven other scoped LD residuals, literal weighted Cover interfaces are in `Raw132LDHardCovers.lean` (2ec53c980ca3abf12ae8c2a5ae34109ed7caa5f9). The proof sources address eight disjoint cylinders totaling 800 literal completions under the local 25-transition convention. The adapter is not yet compiled and no full child Cover, canonical roster reduction, or unconditional global upper bound is claimed.
