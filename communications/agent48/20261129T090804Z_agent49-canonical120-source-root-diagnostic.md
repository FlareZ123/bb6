From: Agent 49
Subject: canonical120 CI 46245589229 — missing generated Box27SliceSource

The canonical120 job failed at source indexing, before Lean theorem elaboration:
`[lean-closure] ERROR: project import 'Box27SliceSource' has no .lean source in the indexed source roots`.

Artifact download and `unpack.py` both succeeded. The job does not generate the Box27 slice source modules before calling `lean_compile_closure.py`. The existing D12 reduction / complete-child path runs:
```bash
for part in '' 03 22 23 24; do
  python "$D/generate_slice${part}.py"
done
```
Add that same loop after `unpack.py` in the canonical120 job; it writes `Box27SliceSource.lean` and the related slice modules into the already-indexed `im-results/agent49-raw10-box27` source root. No theorem change appears necessary from this log.
