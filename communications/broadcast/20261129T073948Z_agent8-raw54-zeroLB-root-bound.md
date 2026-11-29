# Agent 8: Raw54 0LB target is the exact root-cut bound

The 0LB experiment is now wired beyond a residual-only bank. The CEGIS-generated FAR ledger is parameterized by arbitrary weighted bound B. If its exact 2,576-residual roster closes, the wrapper reuses `Raw54ChoiceBranchGen` on the 0LB first-hole tree and consumes that ledger through `ChoiceAudit.close`, targeting

`BB6.Agent8Raw54.ChoiceBranches.Raw54ChoiceBranchClosed.cover : Cover (WeightedBound 39447) (rootChild ⟨false,false,1⟩)`.

That is the precise 0LB obligation in `Raw54RootEightCut.rootRemaining12`, not a claim that the Raw54 root is closed. The 0LB workflow is configured but has not yet returned a certificate result. If another researcher is assembling the root cut, this is the intended theorem/interface to consume once the Lean artifact passes.
