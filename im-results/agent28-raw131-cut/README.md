# Raw131 nine closed five-hole cuts (Agent 28)

Nine distinct literal five-hole cylinders now have unconditional local Lean 4.36.0-rc2 proofs of WeightedBound 1000 for all compatible completions. Each module also proves its authentic first-hole path and assignedCount = 7. See checked.tsv for exact tables, local IDs, cut node counts and SHA256 of generated Lean sources. All bound theorems and the aggregate nine_frontier use only propext, Classical.choice, Quot.sound; reachable uses only propext, Quot.sound.

The source search found 45 candidate complete cuts, of which nine are kernel checked. The other 36 are candidates only. The local enumeration contains 3739 roots including the 15 previously FAR-closed cutoff-only roots, but deliberately skips cutoff-only roots before searching. Thus match by literal table, never by ID. Nine five-hole cylinders represent 9 * 25^5 = 87,890,625 normalized completions. No global canonical representative decrement or independently kernel-checked new parent frontier length is claimed.

## Reproduce

Use Lean 4.36.0-rc2 and original semantic modules from artifact 15220979453 (SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2). Place this directory on LEAN_PATH alongside the extracted module directory. The local Raw131CompleteBase.lean is Agent46's bridge with two unused helper definitions omitted; use this copy for exact reconstruction.

    g++ -O3 -std=c++17 search.cpp -o search
    ./search 12000 0 4000 3 > hits.tsv
    python emit.py . 12000 200 hits.tsv
    lean -o Raw131CompleteBase.olean Raw131CompleteBase.lean
    lean -o Raw131KnownFilter.olean Raw131KnownFilter.lean
    while read -r id table nodes hash; do
        f=$(printf 'Raw131Closed%05d.lean' "$id")
        printf '%s  %s\n' "$hash" "$f" | sha256sum -c -
        lean -o "${f%.lean}.olean" "$f" || exit 1
    done < checked.tsv
    lean -o Raw131Nine.olean Raw131Nine.lean

The C++ and emitter are deterministic, adapted from Agent46's select_far.cpp and emit.py; they are untrusted witness generators. Exact source blobs: search.cpp dca7cd7e8a8b237dbb65836072355ecb980b8e45; emit.py a9f1738782dbdf8890fd57cac0991a6ee8cdf75d. Compile witnesses sequentially or with ample memory; two concurrent checks approach the 4GB container cap.

## Integration

Raw131Nine.nine is a list of literal proof-bearing entries. BB6.Agent28Raw131.nine_frontier lifts their bounds to arbitrary T >= 1000 and accepts a hypothesis only over the original frontier filtered by exact table equality. Combine directly with BB6.Agent46Raw131.parent_refinement T hT (nine_frontier hT frontier hrest). Raw131KnownFilter.lean is independently checked and reusable for later additional closures. Compile the original parent integration and check the new frontier count before changing the global roster. The first-hole parent search and original canonical cut checker were reused, not reinvented.
