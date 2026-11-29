#!/usr/bin/env bash
# Generate and preserve D104 source; source artifacts are not accepted proofs.
set -euo pipefail
if [[ $# != 2 ]]; then echo "usage: $0 FOUND_TSV STRUCTURED_JSON" >&2; exit 2; fi
here="$(cd "$(dirname "$0")" && pwd)"
found="$(realpath "$1")"
structured="$(realpath "$2")"
out="$here/generated"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$out"
# Each process writes one disjoint file. Limit concurrency and JS heap.
seq 0 23 | xargs -P 2 -n 1 node --max-old-space-size=2048 "$here/discover.cjs"
python3 "$here/prepare_banks.py" "$here" "$found" "$structured" "$work/banks"
python3 "$here/prepare_cover.py" --census "$here" --banks "$work/banks" --out "$out"
# Persist the exact discovery data once to avoid redundant regeneration.
tar -C "$here" -czf "$out/census.tar.gz" kid{00..23}.json
git rev-parse HEAD > "$out/preparation-source-revision.txt"
(cd "$out" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS)
echo "D104 generated source and exact census retained; kernel proof acceptance remains."
