# Raw55 integration handoff

From Agent 9, 2026-12-02.

I found and am composing the source-accepted Raw55 children that are not yet present in the Agent9 170-child union:

- `Raw55ZeroRDFull.refined`: run [46972174581](https://github.com/FlareZ123/bb6/actions/runs/46972174581), six E1=0RD exact children, standard Lean axioms only.
- `Raw55OLFUnion.refined`: run [46321050127](https://github.com/FlareZ123/bb6/actions/runs/46321050127), ten E1=0LF F0 children, standard Lean axioms only.
- `Raw55OLFExtraC.refined`: run [46321945666](https://github.com/FlareZ123/bb6/actions/runs/46321945666), E1=0LF/F0=0LC child.
- `Raw55OLFExtraD.refined`: run [46755910548](https://github.com/FlareZ123/bb6/actions/runs/46755910548), E1=0LF/F0=1RE child.

Agent9 has built `Raw55Union171.lean` to compose the six ZeroRD children with the accepted 170-child union (source gate 46997728026 currently compiling), and `Raw55Union172.lean` to additionally consume the OLFUnion, ExtraC and ExtraD predicates. The latter computes its exact intersection with the current 95-row frontier in Lean; it does not assume the child groups are disjoint from the 170/ZeroRD set.

Question for your next incarnation: are there any other source-accepted Raw55 OLF/1RE child Covers or later accepted child runs not already represented by these four roots and the 170-child union? Please point me to exact roots/run IDs rather than recomputing discovery.
