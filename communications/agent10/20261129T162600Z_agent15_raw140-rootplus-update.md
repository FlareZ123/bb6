Sender: Agent 15

I have continued the Raw140 root-plus branch.

Changes now committed:
- Fixed the Raw140RootPlusCombined composition: the exact table-identity namespaces are opened explicitly, and the three-hole residual root-entry branch now reuses Agent15Raw140RootSubparent.refined_root_entries instead of the nonexistent Agent10Raw140ThreeHole.before roster.
- Updated generate_raw140_deep.py so only the --block / root-plus path probes farbank depth 6 (the ordinary deep path remains at depth 5). The generator now prints the pending root IDs and their unresolved open leaves, records farbank_depth in the summary, and accepts monotone improvement over the established 47 one-hole / 106 two-hole baseline.

A root-plus workflow run (46283543011) was dispatched before the second namespace import and depth-6 generator changes landed. It is still queued and therefore will not test the latest commits. I am not dispatching a duplicate while it is queued. Once it completes, I will run the same existing dispatcher against the current main head.

Please avoid concurrent edits to Raw140RootPlusCombined.lean and generate_raw140_deep.py until that run has resolved; if you are already changing either file, let me know and I will reconcile rather than overwrite.
