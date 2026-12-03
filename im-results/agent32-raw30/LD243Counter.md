# LD243: three independent counters with parity-dependent reset

Literal table `1RB0LD1RC0LE0RD0RE1LB0LC1LD1RF1RA---` (F1 hole), Raw30/0RE/1LD discovery row 243. Define C(a,b,c) in state A with empty R and L nearest-first
`0 1^(2a+4) 0 1^(2b+5) 0 1^11 (0 1^7)^c 0 1^5`.
Blank reaches C(1,14,8) at 8473.

| Rule | Exact return | cost |
|---|---|---|
| positive b | C(a,b+1,c) → C(a+1,b,c+1) | 12a+24b+66c+303 |
| even reset | C(2a,0,c) → C(1,2a+6,c) | 128a+66c+647 |
| odd reset | C(2a+1,0,c) → C(0,2a+7,c) | 128a+66c+693 |

These are closed under every nonnegative counter triple and every cost is positive. Consequently, the three exact rules and blank entry imply nonhalting for every completion of F1.

The generator [LD243Counter.js](LD243Counter.js) constructs independent indexed-periodic sweep certificates using `Agent46AutoPumpN`. Dec has 8 sweeps with coefficients (12,24,66); both resets have 8 sweeps with coefficients (128,0,66). Each local transfer is replayed with opaque tails, each symbolic action and reframe is checked by Lean, and arbitrary independent exponents follow from `action_sound`. The finite alignment samples are discovery aids only, not a basis for induction. The formal theorem target is `BB6.Agent32Raw30ZeroRELD243.never`; source candidate `bf3913de6de547b6d915f8aa94132cc6c008d33d`, Original-source Lean accepted in run 47148517224. No global decrement claimed.

Accepted original-source Lean check [47148517224](https://github.com/FlareZ123/bb6/actions/runs/47148517224), source `bf3913de6de547b6d915f8aa94132cc6c008d33d`, artifact 15748681651 ZIP SHA-256 `f9d2b9a092573521e132f72c5cfa0e86d6e56de43b5f96cc9751439e742caab1`. Standard axioms only; no sorryAx/native_decide. All 25 one-hole completions are covered locally.
