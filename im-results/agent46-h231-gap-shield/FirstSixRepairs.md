# First six authentic terminal repairs: no nested call (finite evidence)

A separate JS execution of the direct terminal prologue and repair algorithm (nested_gate.py) on the exact prefix-stripped root recurrence produced the following finite roster. The prologue's clock and boundary were also independently tested against 5000 literal primitive prepared-root executions. No source-level blank replay certificate is asserted.

| Root | Successful moves at entry | Initial post-prologue gaps N | Paired-map calls | B operations | Relative successful moves | Result |
|---:|---:|---:|---:|---:|---:|---|
| 1 | 3 | 0 | 0 | 0 | 63 | return |
| 3 | 124 | 5 | 1 | 5 | 169 | return |
| 8 | 555 | 16 | 4 | 16 | 361 | return |
| 14 | 1522 | 27 | 7 | 27 | 673 | return |
| 127 | 87837 | 199 | 62 | 199 | 25877 | return |
| 11802 | 874896328 | 17719 | 5900 | 17719 | 234475965 | return |

The sixth returns at 1109372293, with 11773 right runs. All six are within the first-level repair theorem (no nested terminal feedback); no actual EXIT was encountered. This narrows the next target to proving the first nested gate absent in **every authentic repair**, not bounding arbitrary tape windows or proving ordinary returns permanent. The prepared-root counterexamples still preclude universal first-level repair safety. No nonhalting or weighted Cover claim.

The detector need not perform full fallback execution unless a nested call is reached. The mathematical rank bounds N and floor(N/2) hold for this first-level repair independently of the finite roster.
