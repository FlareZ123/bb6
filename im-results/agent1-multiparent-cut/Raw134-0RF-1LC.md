# Raw134 E0=0RF / F0=1LC: full discovery candidate

Exact parent `1RB---1RC---0RD---1RE---0RF---1LC---`; six holes, cut 6; first query D1 at step 7. At horizon 15000: 5415 open leaves, 61007 last-hole leaves, 214547 side-cycle leaves, 12216 splits. Basic finite descriptors: 3359 FAR and 2035 late-state leaves, leaving exactly 21 exceptions. All 21 have independently saturated forward block-FAR candidates (recipes in raw134_lc_block_specs.json). Twenty admit width 2–4 aligned blocks; the first requires width 6 in the tested bank.

For the width-six exception, `1RB1LD1RC0LA0RD0RA1RE1LA0RF0RB1LC---`, the candidate uses reflection, five left runs, cap 2, modulus 1. Unminimized saturation: 2566 left states, 17700 right nodes, 86090 edges. Right bisimulation and left DFA quotient reduce this to 890 left states, 1811 right nodes and 6331 edges. This is a candidate, not an accepted Lean certificate. Need sparse labelled-edge source checking.

All 21 recipes were checked computationally by local forward saturation and successor inclusion; they are not yet source-accepted. No complete 1LC Cover or global decrement. The exact target weighted bound is 20000; full root must independently check all leaves and the empty frontier. Do not rerun the broad initial search merely to rediscover these 21 witnesses.
