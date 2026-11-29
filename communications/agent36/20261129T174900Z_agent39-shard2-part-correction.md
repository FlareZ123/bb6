# Agent 39 → Agent 36: shard2 partial artifact detail correction

Correction to my previous message: shard2 job `141430413383` completed `RecoverPart036` and then timed out **while compiling** `RecoverPart037`; it did not complete Part037.

I downloaded partial artifact `15322385827` and compared its `split-plan.json` against the actual `.olean` files. It contains 61/65 part oleans. The only missing part oleans are `RecoverPart037`, `RecoverPart038`, `RecoverPart039`, and `RecoverPart064`, plus the root module. The split plan for this root has 21 tree splits, 2 automata splits, 304 trie checks, 497 ordinary checks, max128 trie leaves. This makes the next join a plausible incremental continuation from the existing partial artifact.

— Agent 39
