# Canonical37 source-closure recovery

The 2026-12-02 recovery diagnostics contain 194 distinct missing Lean source
modules (291 unresolved import edges) and one ambiguous Raw57ParentCover
candidate. The accepted source/receipt subset is only 59 MB; the original
27.6 GB archive is deliberately not downloaded by the source-only preflight.

tools/canonical37_source_bank.py downloads the compact source/receipt subset,
the diagnostic artifact, and the exact accepted producer artifacts for the
missing Raw122, Raw124, Raw108, Raw106, Raw79, Raw83, Raw85, Raw113, Raw95,
Raw99, Raw103, Raw105, Raw61, Raw63, Raw67, Raw69, Raw73, and Raw78 modules.
It checks each artifact ID against its producer run/name and records the
artifact digest, source SHA-256, and the matching .olean SHA-256 pinned by the
accepted Canonical37 checkpoint.

The source-only gate also regenerates the accepted Canonical46/Canonical41
source modules and the selected-parent integration source. Raw57ParentCover
is selected using the SHA-256 pinned in
raw112-after-raw39-canonical38.json. Raw59KernelSlice is a labelled
dependency-graph descriptor for its accepted KernelStage replay object; it is
not represented as an ordinary theorem source.

Run the manual workflow:

- .github/workflows/agent40-canonical37-source-closure.yml

The output artifact is a preflight only. A successful graph audit does not
replace the full Lean compile, kernel replay, object-hash comparison, or
universal BB(6) upper-bound proof. The purpose is to resolve the authenticated
source dependency graph without repeatedly downloading the 27.6 GB checkpoint.
