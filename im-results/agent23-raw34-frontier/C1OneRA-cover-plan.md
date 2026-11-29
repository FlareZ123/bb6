# Raw34 D1=1RD, C1=1RA: complete six-hole candidate (2026-11-29)

Parent: `[21,0,22,0,11,20,16,23,0,0,0,0]`. Fixing six transitions leaves 25^6=244,140,625 physical completions. Proposed `Cover (WeightedBound 3400) parent`; **candidate until full original-source CI accepts**.

The first query is A1. Representatives 3,6,12,14,15,18,24; 7,13,19,25 transport by E/F conjugacy; other children are direct oriented-cycle/halting proofs. The generator uses the exhaustive first-query builder, cap 300 and FAR through size 5:

| A1 code | Tree nodes | Capped leaves | Largest ordinary halting step before capped leaves |
|---:|---:|---:|---:|
|3|16876|162|209|
|6|21601|649|177|
|12|14976|287|127|
|14|16476|1426|79|
|15|22576|364|233|
|18|35676|2023|275|
|24|18051|641|279|

Of 5552 capped leaves, 5211 FAR4 +158 FAR5, 171 symbolic sweep certificates, 11 manual return-invariant proofs, and one late last-hole certificate. No uncovered candidate leaves remain.

The late query row `[21,24,22,12,11,20,16,23,19,4,0,2]` first queries the missing F0 transition after 3392 ordinary moves. The HALT completion halts on step 3393; every other completion has no HALT instruction. The first-one weighting margin is at most five, so 3400 suffices. This is why the bound exceeds the census cap.

Manual return-invariant modules:
- `Agent23C1OneRACounter3.lean`: three variants, exact three-cell binary increment, return duration 12+6k or 20+6k.
- `Agent23C1OneRACounterL.lean`: left two-cell binary counter, duration 22+6k.
- `Agent23C1OneRACounterR.lean`: one-cell right counter, duration 2 or 18+2k.
- `Agent23C1OneRACounterMarker.lean`: marked pair counter, 6+4k or 11+4k on overflow.
- `Agent23C1OneRAPairCounter.lean`: four variants, positive return within a gate language for arbitrary finite suffix, using pair transfer 11 to 10 and exact framed sweeps.
- `Agent23C1OneRACounterFour.lean`: six-cell base-four digits, gate with left (011111)^k0110, positive return with digit carry and transfer; terminal suffix is empty, 1, 01 or 11.

All 11 local return invariants were checked in Lean against copied transition definitions. Full repository-source bridge and aggregate Cover remain source-gated. The 171-entry compressed bank `c1onera-pump-bank.json.gz.b64` decompresses to SHA256 22e4e6cd7f3d7f21a938321a345d7e9b7fb6993083c760867fde0f682ca1c154.

Reproduce with `generate-c1onera-a1child.mjs` and `Raw34D1RDC1OneRA.lean`; manual workflow `agent23-raw34-c1rb.yml` target oneRA. Run 46280981493 was canceled before wasting compute on the stale serializer. Corrected generator commit 243c95c8ec4da0b50444caedadf5f3cf9690c0cd swaps rightward source/destination frame arguments and emits coefficient before constant. Corrected run [46281179188](https://github.com/FlareZ123/bb6/actions/runs/46281179188). No claim of original-source acceptance or new disjoint physical mass before the source gate.
