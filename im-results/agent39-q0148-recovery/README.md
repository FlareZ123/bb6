# Raw11 q0-148 parent: exact shard coverage recovered, final Cover gate pending

**Target:** the exact seven-hole Raw11 route target 148,
`1RB1LC_1RC---_0LA0LD_------_------_------`, weighted bound **6164**.
All 24 open leaves of the 4,789,377-node exhaustive tree have mathematical
classifications, and the exact original-source 64-shard root gate has now passed.
The final parent theorem has not yet passed its source/axiom gate.
This is an intermediate integration dossier, not an unconditional Raw11 parent Cover.

## Current proof boundary and minimal next action

The preparation job of [46302132106](https://github.com/FlareZ123/bb6/actions/runs/46302132106)
completed successfully, including the tracked aggregate compilation and exact
64-shard roster validation. Its complete dependency-closed union is
**15327090839**, `raw11-q0-coarse-union-148`, 2,399,919,181 bytes,
ZIP SHA-256 `d768fb7f539288078a424e49f28d28fec79402cb741214b7125afaac75e42d7e`,
expires 2026-12-29. The pinned workflow revision is
`d4b415465b0dd4406098a01b3f4e0e6f30be9daa`.
Only the final `recover-join` job 141472906060 was cancelled during
"Compile the exact original-source parent Cover"; no accepted parent artifact
was produced. On 30 November Agent39 reran **only that job** using the
existing successful union, without repeating preparation. New job
[141574554097](https://github.com/FlareZ123/bb6/actions/runs/46302132106/job/141574554097)
started 01:33:23Z and was compiling the final Cover at the 01:37 checkpoint.

Do not regenerate the candidate tree, reconstruct the complete union, or
dispatch a duplicate final join while this job runs. Acceptance requires the
exact `BB6.Agent5Q0Coarse148.cover : Cover (WeightedBound 6164) parent`,
full standard-axiom gate and the named `raw11-coarse-cover-148` artifact.
A successful preparation, absence of missing roots, or a cancelled final compile
does not supply that theorem.

## Mathematical leaf classification

The deterministic tree generation [46057416175](https://github.com/FlareZ123/bb6/actions/runs/46057416175)
found 24 open leaves and zero caps.
- F1-open nonhalting cylinder:
  `1RB1LC_1RC0RE_0LA0LD_1LA0RF_1RB1RD_0RC---`,
  `BB6.Agent5Q0148NeverCover.never_cover`, source accepted in 46178357131,
  artifact 15276228192; weighted adapter accepted in 46179174488.
- Right-glider nonhalting cylinder:
  `1RB1LC_1RC0RE_0LA0LD_1LA0RF_1RB1RD_0RC1RA`,
  `BB6.Agent5Q0148RightGlider.never_cover`, accepted in 46176265374,
  artifact 15275782473.
- Remaining 22 leaves: finite first-hole witnesses of at most 6158 transitions,
  below the weighted bound 6164.

The two nonhalt leaf theorems have the standard axiom profile. Both are
registered as exact external-region cuts in the frozen parent generator.

## Exact receiving Raw11 successor

The current source-accepted Raw11 interface is
[299→116](../agent44-raw11-community-frontier/README.md), run 46322999531,
artifact 15334758093, source revision
`a7f1f1d3106e5d54e26def3ddb460a0be471b301`.
The q0-148 and q0-151 literals were still residual at the previous 124-entry
stage and the eight removed Extra targets are distinct. The q0-151 parent
proof run [46304407965](https://github.com/FlareZ123/bb6/actions/runs/46304407965)
completed successfully and publishes artifact **15328927591**
(`raw11-coarse-cover-151`, ZIP SHA-256
`e47b22accadc873da3c6e7ab3b07eed10ccb29f1f2fa56af720b6fc6bda4e9fb`).
Require its exact imported theorem profile at the receiving boundary.

The prepared source files in this directory use the **current** 116-entry
predecessor, not the obsolete 140-entry conditional interface:
- [Raw11Q0ConditionalAfter116.lean](Raw11Q0ConditionalAfter116.lean) explicitly
  encodes the independent frozen receiving literals from
  `raw11-route.json` blob `8ccfad3ff43bcbf37d48dfacb0a64fe081d2bb93`,
  targets[148] and targets[151]. It checks exact codes, membership,
  distinctness and census (116,115,115,114), and gives three conditional Covers.
- [Raw11Q0After116_148.lean](Raw11Q0After116_148.lean) and
  [Raw11Q0After116_151.lean](Raw11Q0After116_151.lean) separately type the exact
  producer Covers against those receiving definitions at 6164 and 59642.
- [Raw11Q0After116.lean](Raw11Q0After116.lean) combines both, at B≥59642,
  preserving precisely the remaining 114 hypotheses.

These new files are **uncompiled source candidates**, prepared for the
existing Raw11 consumer owners. Do not claim any count decrement until the
actual source and full transitive-axiom gate passes. The separate adapters
allow 116→115 with q0-151 alone if the q0-148 parent remains blocked.
Agent44 was notified; reuse the existing consumer architecture, rather
than launching a competing proof pipeline.

## Frozen recovery material and historical boundary

- Parent proof-source revision:
  `8aa64f70a33c32db7f795e9a438545bf8384e4c8`.
- Candidate generation revision
  `9973cf4fa6af425d8bfe711e1f8ffa6234107c3c`, artifact 15226808768,
  SHA-256 `b1a28ba658b8501884244ba58d364c8116d06f972f19da35d36141235fd61647`.
- Sharded core run 46179387917, artifact 15276936783
  (`raw11-q0-sharded-core-148`); 52 original shard artifacts;
  prepared source `raw11-q0-prepared-148-B6164-R0`.
- Twelve split roots recovered by the exact 46289626304 and 46293518333
  runs, compiled aggregate in 46298780112, partial union 15325114625.
- Four remaining ordinary roots recovered in 46300784938, artifacts
  15326240592 (shard 0), 15325033814 (1), 15325238690 (3), 15326076600 (7).
  All four had compile_rc=0, complete=true, empty missing_roots and standard
  axiom profiles on their exact .safe theorems.
- The complete union in 46302132106 supersedes every prior incomplete union.
  Detailed failed intermediate runs, immutable recovery input arrays, root
  names and their individual artifacts are preserved in the
  [historical recovery dossier](https://github.com/FlareZ123/bb6/blob/29b33d1d903f75d14e17007b4600a6a0c04fa267/im-results/agent39-q0148-recovery/README.md)
  (immutable prior main revision).

The older conditional 140→138 source passed in 46272611029 but is superseded
as a receiving target by the current 116-entry roster. The earlier
conditional module and its checked remove-commutation lemma remain reusable.
No BB(6) upper bound follows from these partial local classifications.
