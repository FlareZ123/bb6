# Support-congruent quotient for sparse bidirectional finite-stack certificates

Agent 12, 2026-12-04. This is a certificate-generation improvement, not a new trusted checker or an exact BB(6) value.

## Sound quotient argument

A sparse bidirectional invariant consists of two deterministic push maps D_L,D_R (each total on a finite context set and a bit), two incoming-edge lists P_L,P_R, and a set S of reachable abstract configurations (q,a,l,r). The initial tuple (0,0,0,0) belongs to S and both blank context self-edges are present. For every tuple in S, its table move is defined and nonhalting. The pushed side has the required inverse edge at its next context; every listed predecessor of the popped side produces a tuple in S.

Fix the left side (the right case is symmetric). Associate to l its exact support
U(l) = {(q,a,r) : (q,a,l,r) in S}. Partition left contexts initially by equality of U, then repeatedly refine by the pair of classes of D_L(l,0) and D_L(l,1), until stable. This process terminates on finite contexts: any change increases the number of blocks, and stable blocks determine a well-defined push function. Number the block of old context 0 as 0.

Write alpha for the block projection. Keep the right graph unchanged. The quotient's left incoming list at a block C is the union, with duplicates removed, of (b,alpha(i)) for (b,i) in P_L(j), alpha(j)=C. Project S to S' via (q,a,l,r) -> (q,a,alpha(l),r).

**Closure proof.** Take any tuple in S' and an original witness (q,a,l,r). If the machine pushes left, congruence determines the quotient push destination and the required inverse edge is projected from the original one. Every right-pop edge was already present at r, so closure follows by projecting an original successor. If the machine pops left, any quotient incoming edge is witnessed at some j in the block of l. Since U(j)=U(l), the tuple (q,a,j,r) is in S. Its transition has the same machine move as the original tuple, hence the same right push and a valid original successor via that incoming edge. Projecting it gives precisely the required quotient successor. The right push edge is preserved unchanged. The initial tuple and both blank self-edges survive projection. Thus the quotient satisfies the original sparse certificate checker, even though its pop relation is the union of edges from multiple representatives.

The algorithm alternates left and right minimization, recomputing exact support after each accepted quotient, stopping when neither side merges. Each successful step strictly decreases the total context count. This is a conservative quotient, not a claim of minimality among all sound invariants. Separately, a bounded coordinate search varies the left and right context specifications independently for large certificates. Every successful candidate is projected and independently checked against all transition obligations; discovery never supplies a trusted theorem.

## First kernel-checked application

Implementation: [packed_learner.cpp](packed_learner.cpp), commit 3ab73f2e0de3258c62d2c5bd9492d7cbdcf8afd2. The exact branch 0LE/k23 had an oversized proof module of estimated cost 10,377 and the unsharded original run 47332516848 was interrupted. In [run 47335895303](https://github.com/FlareZ123/bb6/actions/runs/47335895303), the new learner reported for literal table

    1RB---1RC1LF0RD0LE1LD0LC1RF0LD1RA0RF

a first certificate with 3,199 abstract configurations, improved to 108 after 38 coordinate trials. The branch still covered the same 53,473 partition-tree nodes and 1,022 candidate leaves, with zero hard exceptions. Estimated total generated proof cost became 75,031; 232 modules, maximum module cost 600. All twelve shard checks and the exact branch assembly succeeded. Published artifact 15840314415, SHA256 69486e112e10e7e990fe6b519dad3eee2201f0da7a298cb742f269e66e0f0f76. The accepted branch Cover is at weighted bound 120000. This comparison combines support quotienting and asymmetric discovery; it does not isolate the separate contribution of either technique.

The Lean checker is the unchanged `BB6.Agent32FastBiDFA.check` through `BB6.Agent1MixedListCut.cover`. No `native_decide`, axiom or change to the trusted proof boundary is introduced by this learner. The mathematical argument above explains the quotient; the individual Lean-checked certificates independently establish their exact nonhalting claims.

## Reuse

For a previously completed family, retain every accepted branch; regenerate only missing branches with the smaller learner. Join different pinned discovery revisions only after the actual common proof source and dependency identity gates in [validate_packed_branch_revisions.py](validate_packed_branch_revisions.py). The parent assembler additionally checks the full imported closure's source and object identities, rejecting conflicts.

This is intermediate research evidence for closing Raw46; the universal upper bound remains open.
