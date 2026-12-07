# E0=1LF: exact new hard-leaf bank
First discovery run 47528591609; exact successful 1LF leaf bank artifact 15935693790, SHA256 40cf82b85dca2d5cef6e069becd57b5f794ce06384bb6432741c90cef8a0b9fe.
Three earlier direct nonhalting certificates accepted; all eight frozen remaining rows now have source-accepted certificates.

| id | table | status |
|---|---|---|
|3882|1RB0RC0LA1RA1LD0RB1LE---1LF0LC1LA1LA|original-source Lean accepted [47855299447](https://github.com/FlareZ123/bb6/actions/runs/47855299447)|
|3885|1RB0RC0LA1RA1LD0RB1LE---1LF0LC1LA0RC|original-source Lean accepted [47853833212](https://github.com/FlareZ123/bb6/actions/runs/47853833212)|
|8080|1RB0RC0LA1RE1LD0RB1LE---1LF1LC1RA0LF|[proof; source-accepted in 47858803491](1LF8080.md)|
|8228|1RB0RC0LA0RA1LD1RB1LE---1LF0LD1RA1LB|original-source Lean accepted [47879425071](https://github.com/FlareZ123/bb6/actions/runs/47879425071)|
|10427|1RB0RC0LA---1LD0RE1LE1LC1LF0LD1RA1RF|[proof; source-accepted in 47858803491](1LF10427.md)|
|11529|1RB0RC0LA---1LD0RF1LE0LD1LF1RE1RA0LD|[tracked source](OneLF11529.lean); source-accepted in 47858803491|
|27883|1RB0RC0LA---1LD0RF1LE0RA1LF0LD1RC0LE|original-source Lean accepted 47529623168|
|34119|1RB0RC0LA---1LD0RE1LE0RF1LF0LE1RD1RA|[proof; source-accepted in 47858803491](1LF34119.md)|

27883: F, head at right frontier, blank-right zipper after 1768 literal steps has left word P++T. For every arbitrary left suffix L, 283 exact steps transform (F,P++L,[]) to (F,P++B++L,[]), with |P|=45, B=101101010. Induction on rep B gives exact unbounded execution with constant 283-step growth. Local Lean copied-interface test passed; Original-source Lean gate 47529623168 passed. No entire-parent closure or global decrement claimed.

3885: [OneLF3885.lean](OneLF3885.lean). In the original zipper convention (left list includes the scanned cell), the exact blank entry at 2,778 transitions is A(P++T,[]). For any untouched left tail L, 9,407 transitions send A(P++L,[]) to A(P++B++L,[]) with |P|=49, |B|=71, |T|=8. Original-source Lean gate [47853833212](https://github.com/FlareZ123/bb6/actions/runs/47853833212) passed at commit 98d5ba028cdd62fc5c82834bef86453a1578e95f, including exact dependency closure and standard-axiom audit.

3882: [OneLF3882.lean](OneLF3882.lean) translates in the opposite direction. At primitive step 12,814 the blank run is A([],P++T). For arbitrary untouched right suffix R, 3,890 transitions send A([],P++R) to A([],P++B++R), with |P|=56, |B|=20, |T|=66. The entry is chunked into 13 literal equalities. Original-source Lean gate [47855299447](https://github.com/FlareZ123/bb6/actions/runs/47855299447) passed at commit c4f644cd9cdab799df611c383daf88175e1026d8, including exact dependency closure and standard-axiom audit. No whole-parent or global decrement yet. Next: consume all eight exact leaf proofs in the six-hole 1LF receiver.

Exact partial receiver gate [47858803491](https://github.com/FlareZ123/bb6/actions/runs/47858803491) passed with seven of eight frozen hard leaves consumed. 8228 subsequently passed its independent source gate; this is not yet a full-parent theorem.

8228 has a frozen phase-aware PDS-discovered BiDFA certificate, with 8,698 configurations and 464 inverse edges; independent Python and JS static replays succeeded. See [8228 certificate and exact macros](OneLF8228.md). The existing receiver now emits `OneLF8228PDS.lean` from the exact frozen witness and consumes all eight literal rows. Original-source acceptance succeeded in [47879425071](https://github.com/FlareZ123/bb6/actions/runs/47879425071) (artifact 16086423082); the full parent join [47879463520](https://github.com/FlareZ123/bb6/actions/runs/47879463520) remains pending.
