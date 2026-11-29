# B1=0LA final parent candidate (29 November)

All eight premises of the already-accepted Raw44B10LAJoinFurther.complete now have complete generated child inventories. Six are individually kernel accepted; two await full checking. Proposed common bound 7107. Raw44B10LAClosed.lean is an unaccepted final assembler.

| C1 | canonical nodes | hard | pumps | FAR | deep n-gram | cycles | last hole | bound |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0RE | 61609 | 573 | 500 | 35 | 3 | 34 | 1 | 7107 |
| 1RE | 81865 | 638 | 585 | 23 | 1 | 28 | 1 | 2082 |

0RE compressed bank blob 0f4a86369eb6c7606383944e7aedb786435c13d8. For 1RE regenerate using node im-results/agent16-raw44/regenerate_re_witnesses.cjs 1RE (deterministic base search, exact exceptional witnesses retained). Run reproduce_b1lc.py OUTPUT --b1 0LA --c1 0RE --module-nodes 350 or --c1 1RE --module-nodes 400 with the corresponding --witnesses file. Local 0RE stopped at 41/212 modules due to OOM in Root_08NG1; 1RE reached 166/235 at 07:47 and continued. No global roster decrement. Remaining work is full checking and joining, rather than searching for residual witnesses.
