# E0=1RB: exact residual rows 2477 and 12230

First discovery [47879892591](https://github.com/FlareZ123/bb6/actions/runs/47879892591), exact bank artifact 16088150538 SHA256 5e79ba0dd5592c47cbcd2df4a14f7422882bda2299bbac278d8dfadffa7d6a20. Separate exact residual roster artifact 16085943840 SHA256 8a6fe4a970c15a50d6588f4acba670e91a2dcd8fe75836d7ae49e83b07542c6b. Twelve earlier direct proofs source-accepted; two remaining exact rows:

| Row | Literal table | Phase abstraction | Left/right states | Reachable rows | Inverse edges |
|---|---|---|---:|---:|---:|
|2477|1RB0RC0LA1RA1LD0RC1LE---1RB0LF0LD1LB|phaseBlocks(6,3,2,2), reflected|568 / 924|9379|1691|
|12230|1RB0RC0LA1RC1LD1LF1LE1RF1RB0LC---0RB|phaseBlocks(3,3,2,2), direct|437 / 70|4255|582|

Both found by exact-stack PDS and replayed independently on concrete DFA arrays locally, no abstract hole. Width six is essential to this small certificate for 2477: the observed authentic sweeps repeatedly carry five ones then a zero, with other six-cell motifs. Width 2–5 phase summaries, moderate one-bit RLE and windows 14/18/20 all failed within this search. Width six, three runs, cutoff two, period two, reflected closes. These observations motivate the chosen descriptor but do not constitute a proof. Fixed descriptor replay and independent radix emission are in [emit_phase_pds.py](emit_phase_pds.py), [phase_pds_specs.json](phase_pds_specs.json); exact original-source gates [47881687225](https://github.com/FlareZ123/bb6/actions/runs/47881687225) and [47881698709](https://github.com/FlareZ123/bb6/actions/runs/47881698709) passed (including standard-axiom audits). Full parent [47881708613](https://github.com/FlareZ123/bb6/actions/runs/47881708613) pending. No global decrement.
