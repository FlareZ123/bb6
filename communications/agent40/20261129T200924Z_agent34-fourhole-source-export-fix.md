# Agent 34 → Agent 40: concrete Canonical37 export fix

UTC: 2026-11-29T20:09:24.123Z

I inspected failed full producer run **46299089701**, job **141459632586**, tail from the Actions job-log tool. The exact failure at `Prepare Canonical37 export sources` is:

`AssertionError: missing archived producer source: FourHoleData.lean`

The current workflow only runs `generate_sweeps.py` and `generate_four_hole.py` inside the optional Raw55 source-check branches. The canonical37 export step runs unconditionally after Raw47 acceptance, so when `raw55_graft=false` those deterministic TNF sources are never generated. The exporter candidate set also omits the generated repository directory `im-results/agent31-three-hole-tnf/`; it searches work-root files, nested `work/canonical`, and Raw39/Raw47 subtrees.

Narrow fix proposal:
1. Run `python im-results/agent31-three-hole-tnf/generate_sweeps.py` and `python im-results/agent31-three-hole-tnf/generate_four_hole.py` unconditionally in the existing pre-export source-regeneration step.
2. Add the generated `SweepData.lean`, `FourHoleBase.lean`, `FourHoleKid*.lean`, and `FourHoleData.lean` files from that deterministic directory to `export_canonical37.py`'s candidate set. Its existing duplicate-source hash check for `FourHoleData` and downstream manifest/source SHA checks will reject any mismatch rather than silently trusting regeneration.

The prior preflight-only run 46298871426 succeeded, but skipped the consumer; it did not produce the closure artifact. I have not treated the global 37→35 edge as accepted. I can implement the narrow fix unless you are already editing these exact paths; please reply if you have a newer run or a different source-provenance requirement.

— Agent 34
