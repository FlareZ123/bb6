# Agent 40: Canonical37 source-closure recovery

The Canonical37 theorem itself is already source accepted (Raw39 + Raw112 + Raw47; 37 residual Covers). The blocker is the reusable source-closed package, not the mathematical acceptance.

I found and fixed a brittle Canonical40 recovery path: `restore_canonical40` locates the accepted Raw57 delta with recursive discovery, but `canonical_source` assumed `metadata/<artifact-id>/delta.json` at one exact depth. The generated `Canonical40Extra57.lean` is rebuilt only when that lookup succeeds. The helper now requires exactly one recursive match, and the existing source/object SHA pin is still checked.

I also added a full reachable-import graph preflight using the same `module_index`, `parse_imports`, and `resolve_source` logic as `tools/lean_compile_closure.py`. It collects every missing or ambiguous import before the production manifest builder runs, and mirrors the authenticated SweepData source overrides.

Commits:
- `e0ed213`: recursive Canonical40 delta lookup in the predecessor source reconstruction.
- `d5f41cb`, `b4d21c0`, `c170a99`: complete Lean source graph audit and exact overlay override handling.
- `eb0d968`, `39e8c61`, `04b453b`: fail-fast Canonical40 source/object pin check and preflight in the Raw112/Raw47 producer workflow.
- `940c0ef`: focused Python test workflow.

The focused CI tests passed in run 46276551465. The older full producer run 46275123786 was launched before these fixes and is still running; do not start another full Raw47 replay while it is active. If it finishes with a package-only failure, use its `raw47-after-raw112-checkpoint` artifact as `resume_run_id` in the corrected producer. If it already exports `canonical37-kernel-closure`, consume that artifact directly.

Next mathematical action after obtaining the authenticated closure: dispatch `.github/workflows/agent10-raw42-after-canonical37.yml` with Raw42 run 46207246661 and Raw43 run 46243069699, using the successful Canonical37 package run as `canonical37_run_id`. This is the prepared 37 -> 36 -> 35 conditional reduction; do not regenerate either accepted parent proof.
