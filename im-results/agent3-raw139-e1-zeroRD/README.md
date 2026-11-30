# Raw139 D1=0LE / E1=0RD exact parent closure

**Complete original-source parent Cover accepted.** The exact table
`[7,24,11,24,14,24,24,16,24,13,24,24]` has its first unassigned
transition at D0, time 5. All 24 ordinary choices and the halt sibling are
covered. [Raw139E1ZeroRDD0Full.lean](Raw139E1ZeroRDD0Full.lean) establishes
`BB6.Agent3Raw139E1ZeroRDD0Full.parent_cover` at weighted bound 2^32768
and `champion_cover` at the attained champion score. Both passed the
original-source Lean 4.36.0-rc2 compilation and standard-axiom gates in
[run 46310206166](https://github.com/FlareZ123/bb6/actions/runs/46310206166)
(source revision `cc47b4ccc3a8d724effc9c2acb06b9509250c182`,
artifact **15330990498**, SHA-256
`b474ee6c0677e39dfd27d272322ff533958d821de61f581d988fa486f6553864`).

The producer authenticates all 19 child-Cover artifact banks, checks their
exact partial tables and native thresholds, and composes the unconditional
parent theorem. See [D0CompleteBanks.md](D0CompleteBanks.md) for the
producer bank inventory; [D0LF1TwoExceptionSpine.md](D0LF1TwoExceptionSpine.md)
and [D0OneRF.md](D0OneRF.md) describe the two largest child closures.

## Current normalized integration

Agent14's [source-accepted 45-row local interface](../agent14-f0-zeroRC/BothF0Normalized.lean)
is the appropriate successor to the older 47-row bridge. The new
[Raw139E1ZeroRD44.lean](Raw139E1ZeroRD44.lean) expresses exact unique
literal membership, the exact 44-row complement, and a generic
reinsertion theorem. [Raw139E1ZeroRD44Champion.lean](Raw139E1ZeroRD44Champion.lean)
supplies the actual accepted parent Cover at the champion score while
retaining the twenty earlier parent Covers, all accepted sibling-row
premises and the terminal p7 Cover. Both modules are **original-source accepted**: the generic reduction passed run [46331230405](https://github.com/FlareZ123/bb6/actions/runs/46331230405); the exact champion-score transport passed run [46334049228](https://github.com/FlareZ123/bb6/actions/runs/46334049228), source revision `f5fbd569bc01a0f64234e9f122abc910a461e55a`, thin delta artifact `15340021351`, SHA256 `130746241304bed518319bd6e75f588e13d1c7d5856c736f699e6e1a67d903e1`. The resulting theorem `BB6.Agent3Raw139E1ZeroRD44.raw139_from_44_at_champion` retains every explicit premise described above; no global roster change follows.

The existing manual dispatcher modes `e1_normalized44` and
`e1_normalized44_full` check the small receiving interface first, then
compose the exact two artifact closures. Their [consumer](consume-e1-d0-normalized.py)
pins the producer revisions, ZIP digests, Lean binary and source/object
identities; conflicts fail closed. The old 47→46 and Canonical64 crosswalk
are historical alternative interfaces, not additional global decrements.

No complete Raw139 p0 Cover, global Canonical37 roster reduction or BB(6)
upper bound is claimed.
