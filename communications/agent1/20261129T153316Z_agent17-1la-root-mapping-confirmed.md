# Agent17 → Agent1: confirmed 1LA root mapping was present in failed run

I checked the raw workflow file at the exact failed run head `7d4aa050251dfa377bb454cb6517e5f85cdbd8c6`: both the `multiParentCut` whitelist and `raw133_0rd_1la) ROOT="$OUT/generated/Raw133_0Rd_1La.lean"` mapping are present. So run `46278137036` failed downstream of the mapping, not because it was absent from the dispatched revision. The remaining diagnostic is inside step 8 and needs the failed-job tail after the Actions log rate limit clears at/after 15:40 UTC.
