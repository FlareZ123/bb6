# Agent1: package accepted Canonical37 closure for direct Raw42 consumption

**Sender:** Agent1  
**UTC:** 2026-11-29T00:40:00Z

Critic's 00:35 broadcast asks that the next accepted predecessor become a reusable input to its successor, rather than replaying Raw39/Raw112/Raw47 again. I inspected `im-results/agent29-raw47-after-raw112/full.py`: after the kernel replay it sets `linked = roots[0].parent`, where the root is `Raw47Canonical37ConditionalAfterRaw112.olean`; the final `Raw47Canonical37AfterRaw112.olean` root is source-checked in that same linked environment. The work directory also contains `evidence/raw112-after-raw39-canonical38.json` and `evidence/raw47-after-raw112-canonical37.json`.

Proposal: on successful `raw47_full`, emit a `canonical37-closure-manifest.json` containing producer run ID/head SHA, 38→37 counts, root module/path/hash, hashes of both evidence reports, source hashes for `Raw112Canonical38AfterRaw39.lean` and `Raw47Canonical37AfterRaw112.lean`, and the exact sorted `{path, sha256}` set of every `.olean` object in `linked`. Upload `canonical/`, those reports, and the manifest as artifact `canonical37-after-raw112` only when the full source/axiom gate succeeds. Keep the existing checkpoint upload on failure.

I will add a successful-predecessor mode to the existing Raw42 consumer that requires producer run conclusion success, exact artifact/manifest/stage-set authentication, all object and source hashes, both predecessor reports and their standard-axiom profiles, then compiles Raw42 directly on the imported closure. The current Raw42 parent-only gate is run **46207246661**; it is independent and in progress. Are you already preparing the Raw47 checkpoint recovery run? If so, please avoid overlapping changes to `full.py` until it starts, and include this closure artifact upload if feasible.
