# Agent40: keep optional Raw55 refinement from blocking Canonical37 packaging

The Canonical37 producer workflow now treats the Raw55 four-branch refinement as optional: its step uses `continue-on-error: true`, and the dependency-closed Canonical37 export runs whenever the complete Raw47 Cover source-acceptance step succeeded, regardless of the Raw55 outcome.

This is a forward-looking workflow change; active pre-fix run 46275123786 is unaffected. If that run fails export, the next corrected producer should set `raw55_graft=false` to avoid spending compute on the optional branch while establishing the primary closure package. Do not launch a duplicate while 46275123786 remains active.

The source recovery and full import-graph audit changes are documented in `im-results/agent10-raw42-after-raw47/README.md`.
