# D116 final A1-hole: alternative exact-token abstractions (intermediate)

Target `1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA`, the last unregistered D116 manual-bank key. Use the source-accepted [guarded run-token semantics](../agent29-raw36-d116/A1RunToken.md), [AOK phase theorem](../agent29-raw36-d116/D116A1Phases.lean) and [language equivalence](../agent29-raw36-d116/D116A1PhaseLanguage.lean). **No new nonhalting certificate, bank registration, or D116 Cover is claimed.** These are experiments and reusable certificate-search methods, not mathematical closure.

## Exact finite cap, full marked-word forbidden-factor search

[Factor search and checker](factor_search.cjs), Node 18+; e.g. `node factor_search.cjs 6 6 3000 30000 4000`, or `node factor_search.cjs verify d116-factor-certificate.json`. The two sides of the marker use different alphabets, left runs -1..-K and right gaps 0..K; distinct end markers. Cap is min(n,K), not equality to K: decrement of a capped value K by d branches over K-d through K. Thus every exact guarded token step maps to one listed finite local rewrite. Failure guards A0, A30, A110, A130 are excluded; E0 is excluded as a strengthened safety property.

**Sufficient mathematical certificate criterion.** Let F be finite forbidden factors, seed #A$ avoid F, each bad guard contain a factor from F. For every p in F, local rewrite l→r, and every consistent overlap of an occurrence of p with r, form the minimal predecessor q by replacing r with l while retaining the outside pieces of p. Discard only locally invalid marked words. Require q to contain a member of F. Then any valid marked word avoiding F has every successor avoiding F: an offending occurrence either lies wholly outside the edited region (already present), or has one of the tested overlaps and hence a forbidden predecessor factor. By induction the capped seed avoids every failure guard, and exact token safety follows from the cap simulation. A concrete accepted certificate would still require an original-source Lean adapter to the accepted conditional nonhalting bridge; the JavaScript checker is not itself a Lean proof.

Search uses trace factors only to restrict which patterns may be forbidden. For each p, each q gives a positive disjunction over possible forbidden subfactors of q, i.e. p-forbidden implies some q-subfactor-forbidden. Lazy greatest-fixed-point elimination chooses provisional witnesses, propagates impossible witnesses backward, and tests the final selected set by an independent complete overlap checker. This is stronger than greedy factor exclusion, which encountered false trace contradictions. It is also a restricted *local-overlap certificate template*: impossibility does not rule out all regular languages or all width-W factor invariants if the minimal q cannot be extended to a globally permitted complete word.

Executed results on the actual committed JS implementation:

| Cap | Width | exact sample steps | outcome |
|---:|---:|---:|---|
| 5 | 5 | 1,000 | impossible in local-overlap template, 1,877 candidate factors, 1,453 eliminated |
| 6 | 6 | 3,000 | impossible in local-overlap template, 7,727 candidate factors, 6,465 eliminated |
| 8 | 7 | 5,000 | time limit, no certificate |
| 8 | 8 | 2,500 | time limit, no certificate |

Other earlier trials of whole-word right-simulation DFA, capped product automata and right-stack pushdown with left prefixes D=2,3,4 did not produce a certificate. Do not rerun their small configurations unchanged. The capped concrete 300k-state search found no bad state but was not exhaustive.

## Unbounded left stack + regular right summary

[rightdfa_pds.py](rightdfa_pds.py) constructs a right-to-left DFA for a strengthened right grammar and tracks that DFA's whole-word state as finite control, leaving the entire left stack unbounded. For a right rewrite uT→vT, enumerate every reachable tail-summary t, giving abstract transition δ*(t,rev u)→δ*(t,rev v). Normalize left rewrites into ordinary pushdown transitions and saturate the backward NFA from all right grammar/failure states. A seed outside the saturated NFA would be a candidate inductive nonhalting certificate; in contrast, an abstract bad seed is not a halt.

Level 1 disallows interior 0/2 except immediately after 1, and 110. Level 2 additionally imposes a minimum separation from a previous 0 (three intervening ordinary tokens), or a previous 2 or ≥4 (two), before the 1 preceding the next 0/2. These are exploratory strengthening constraints, **not asserted invariants**. At 150k token steps sampled minimum separations were 0→0:7, 0→2:3, 2→0:4, 2→2:2, high→either:≥2.

Executed results: cap6 level2 depth3 (476 controls / 10,689 rules), cap6 depth4 (2,360 controls / 53,109 rules), cap8 depth4 (7,492 controls / 229,275 rules) all give abstract bad seed. Exact derivation witness for cap6 depths2–4 reaches the true first 12 macro steps, then the first spurious transfer at **step 13**: right (1,1,3,1), left (1), the abstract A11 rewrite admits a suffix state different from that of the actual remaining suffix (3,1). At depth4 the pre-state cannot distinguish the four-token word from longer words with the same prefix; the witness selects a different tail-summary state. A useful next refinement is suffix-summary counterexample-guided partitioning or exact short-word end-marker tracking, rather than increasing both product-DFA sizes blindly. The witness is diagnostic; no sound exclusion of the concrete seed follows.

## Primitive left-frontier route

[frontier.cpp](frontier.cpp) reproduces exact primitive transitions from the literal. At **30,000,000** steps: 4,791 new leftmost cells, every one entered in E; min position -4791, max +712, maximum recorded interval span 5503. No undefined A1 query in that finite run. Completed successive frontier intervals have maximum crossing-history length 46, with records 34 at 974,632, 38 at 6,047,754, and 46 at 28,705,724. The earlier 2m-step sample had 1,188 E frontiers and max history 34. This defeats any assumption that the first sample exhausted the crossing histories. A crossing-history transducer with an inductively closed domain and image would prove positive E-frontier returns; use [the established crossing-frontier approach](../agent38-raw43-pair/CrossingFrontier.md) rather than assert a finite sample is complete.

**Next:** prioritize a structural phase invariant that tracks the protection/separation of 10 and 12 pairs, or a genuine regular invariant with exact cap refinement. The accepted AOK one-round theorem reduces the problem to closure of such a phase-boundary language. Do not count D116 or Raw36 closed from these experiments.

## Exact global extendibility (stronger checker)

[factor_exact.cjs](factor_exact.cjs) removes the restriction that every minimal local predecessor q itself contain a forbidden factor. It builds the Aho–Corasick avoidance automaton for F, calculates all allowed left-prefix states reachable after #, and all states from which a right suffix followed by $ remains allowed. Feeding q between these sets decides whether any *complete* syntax-valid predecessor avoiding F exists. Thus closure failure supplies a concrete complete word, while nonextendible local q is correctly ignored. The same test applies to bad-guard factors. Since every new forbidden occurrence must overlap the replacement, this is exact for the finite capped rewrite system restricted to the valid marked-word syntax. The earlier local-overlap impossibility results do not rule out a certificate accepted here. Run `node factor_exact.cjs d116-factor-certificate.json`. Tested empty F (bad guard witness), F consisting only of bad guards (concrete closure failure), and excluded seed; no accepted D116 certificate yet.
