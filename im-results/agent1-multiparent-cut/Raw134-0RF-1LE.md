# Raw134 E0=0RF / F0=1LE — complete discovery candidate

Parent `1RB---1RC---0RD---1RE---0RF---1LE---`, six holes, 25^6 literal completions, cut 6. First query F1 at step 7. The base adapter compiles against the exact compiled source artifact 15296881829 from accepted Raw134Rf run 46228103708, using Lean 4.36.0-rc2.

Independent scanner reproduction at horizon 1200: 3914 open leaves, 52491 last-hole leaves, 190133 side-cycle leaves, 10719 split nodes. At horizon 15000: 3900 open, 52493 last-hole, 190145 cycle, 10719 splits. The seven original difficult open cylinders include two one-hole C1 arrivals at steps 1890 and 14635. The remaining five have finite two-sided automata with the existing extended block RLE descriptors:
 
| Table | Descriptor width,runs,cap,mod |
|---|---|
| 1RB1LF1RC---0RD0LA1RE0RA0RF0LC1LE1LD | 6,1,1,1 |
| 1RB0LC1RC---0RD0RB1RE0LA0RF1LD1LE0LF | 2,3,2,1 |
| 1RB0LE1RC---0RD1RB1RE0LA0RF1LD1LE0LF | 3,1,1,2 |
| 1RB0LA1RC---0RD---1RE0RE0RF1RA1LE1LF | 6,3,1,2 |
| 1RB1RA1RC1LB0RD0LC1RE---0RF1LA1LE1RF | 5,3,1,1 |

Basic descriptor search at the longer horizon produced 2606 FAR and 1289 late-state candidates with just these five exceptions; extended search supplies each exception. The discovery partition is a candidate, not a theorem. Reproduce in the existing workflow with `target=multiParentCut,parent=raw134rf_1le`, or `python im-results/agent1-multiparent-cut/run.py raw134rf_1le OUT`. The original proof gate checks each finite certificate, cycle, last-hole bound, table match and composition. Intended root WeightedBound 20000, standard axioms only. No accepted full Cover or global decrement is asserted yet.

The exact parent is one of seven open F0 children in Raw134Rf's previously accepted shallow cut; all remaining siblings must still be covered. Do not replace the previous 17 accepted children.
