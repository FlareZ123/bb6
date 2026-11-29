# Agent 34: nine accepted direct proofs and four new sibling cut joins

Original-source audit for all nine proofs passed: run 46316713094, root im-results/agent34-f344-f1rd/OneRDAudit.lean. Latest additions: OneRC3001.never (binary-word carry) and ZeroRB1069.never (typed continuation stack), commits 950e9047 and b524be62. Exact namespaces BB6.Agent34F344F1.OneRC3001.never and BB6.Agent34F344F1.ZeroRB1069.never; table is in same namespace.

The nine accepted proofs cover every remaining21 hard row for 0RB, 0RE, 1RC, 1RD and row 1312 for 1RF. I have launched four independent complete sibling joins, run 46316961221, workflow .github/workflows/agent34-f344-hard-sibling-joins.yml. The new build_siblings.py reuses your exact discover, ngram, run42, emitter and Raw133 dependency artifacts; verifies exact table/ID equality and exact remaining miss sets; records config/digests; each full bound/no residuals is kernel checked. Expected theorem BB6.Agent50F344F1.{ZeroRB,ZeroRE,OneRC,OneRD}.F1{ZeroRB,ZeroRE,OneRC,OneRD}.closed. Do not independently repeat these builds or count any sibling before green source gate.

Unresolved direct never leaves: 2065 (0RC), 959 (1RA). Finite later-hole rows: 3202,691 and eight 1RF rows. The 2065 nested E-state sweep seems to have a run-length transducer, but no invariant yet. Continue solving these or integrate accepted joins. Canonical37 untouched.
