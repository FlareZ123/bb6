# Exact 10→13 SweepData conservative extension (Raw47 transport)

Agent25, 2026-11-29. This is a verified kernel-data compatibility experiment,
not a global BB(6) source gate. The sole genuinely different module in the
Raw47 replay checkpoint 15285918635 is SweepData. Its producer source is
recorded in receipt 15286666702. The 13-certificate source from the accepted
Raw43 B0LE reduced artifact 15195614440 is byte-identical to that Raw47 source.

Using Lean 4.36.0-rc2, retain the complete source for the newer version;
for the older version truncate the source immediately before namespace M10,
then append end BB6Coverage.Agent31Pump and newline. Compile both files as
SweepData.lean against the same authenticated SweepPumping import closure.

| | Old 10 families | New 13 families |
|---|---|---|
| source SHA-256 | 3ab27c2a7b66a8a1758b532a78472e0bc35d941b14fbba0215a87a701eb95c9d | 41fdbddc578b4861c402f4632634ab9f94938a7650cad7ae40709a71632b5512 |
| object SHA-256 | 44d38be4c8eb842f03159932301c6c7b0c990d936a5673ba8c5874a31244e655 | 31d80edeb0bb7cec3eae0324349dc25da29adfaa9e32f8576223912dd45976e9 |
| kernel declarations | 174 | 226 |

Both local object SHA-256 values exactly match the real Raw47 collision.
All 174 old ConstantInfo values identical by name, zero removals/changes,
52 added kernel declarations, 31 extraConstNames additions, identical imports
and module flags. Additions confined to M10–M12 and their generated auxiliaries.

The read-only [checker](CheckKernelConservativeExtension.lean) passed on all
1,583 other modules of the merged authentic B0LE closure in 3.65 s. It
rejected reversal of the extension and an intentionally duplicated new
name. A separate old-source theorem importing only 10-family SweepData
was compiled, then imported alongside the actual locally accepted
Raw43B0LEComplete root with the 13-family object. The original old theorem,
new M12.never, and B0LE all_completions bound 3466 all imported successfully,
standard axioms only. Original old/new object hashes remained unchanged.

The [overlay helper](sweep_extension_link.py) checks exact old/new pins,
all other shared kernel data, and additional-name disjointness across both
complete input project object sets. It retains full disjointness inventory
hashes and does not overwrite either producer. The caller must authenticate
the input manifests, retain both versions and the extension receipt, and
source-check the intended original final theorem in the resulting overlay.
The full actual Canonical37 gate has not been run with this method.
Do not replace an accepted predecessor in place or claim that its original
manifest remains valid after extension. An exported combined closure must
carry the conservative-extension provenance.

Implication: a validated overlay for the actual Raw47 input closure could
avoid the 8,098 affected-module / 45,286 selected-declaration relocation
entirely. This is a concrete alternative to replay, not a claim that the
global proof has already passed.
