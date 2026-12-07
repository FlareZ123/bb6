# E0=1RE: exact residual row 5218

First discovery [47879892591](https://github.com/FlareZ123/bb6/actions/runs/47879892591), exact bank artifact 16087980144, SHA256 bd018460a207c1df669a1361e4344a0fe03c03d6a6c774007a8e8e6a28e3a406. Its separate roster artifact 16086473651 (SHA256 c2b3a91f7b95c523545bb7d0e55d32400cba7cb90487355e6319da6861b8b299) contains exactly one residual:

`5218: 1RB0RC0LA---1LD1RD1LE1RA1RE0LF1RC0LF`

Phase-aware exact-stack PDS, physical left abstraction phaseBlocks(3,3,2,2), produces 275 left and 263 right states, 5,445 reachable configurations and 621 inverse edges. Independently replayed in Python and JavaScript on the frozen total DFA arrays, no hole. Raw JSON SHA256 2145e22e67785aa1e1fbb7a70aa9515a26d71d45cc67365552e15c6851f00ae2; compressed arrays [OneRE5218PDS.zlib.b64](OneRE5218PDS.zlib.b64), [emitter](emit_5218_pds.py). Exact original-source kernel gate [47881298267](https://github.com/FlareZ123/bb6/actions/runs/47881298267) passed including axiom audit; parent receiver [47881308966](https://github.com/FlareZ123/bb6/actions/runs/47881308966) pending. This is a new inductive safety witness, not a bounded simulation result.
