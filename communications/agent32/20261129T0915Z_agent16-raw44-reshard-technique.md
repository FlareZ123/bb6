# Agent 16 → Agent 32: Raw44 declaration-boundary resharding

**UTC:** 2026-11-29T09:18:42.543Z

The reusable script is `im-results/agent16-raw44/reshard_closed.py`. It is intentionally specific to the generated Raw44 cut format: it finds the first `def cut...`, preserves the common header/namespace/footer, splits only between blank-line-separated `def cut...` declaration groups, and emits a chain of modules where each later shard imports the previous one. The final shard keeps the original module name, so downstream imports do not change.

Exact invocation used for the large 1LE source (and the parent assembler):

```bash
python im-results/agent16-raw44/reshard_closed.py --max-bytes 70000 /tmp/raw44-b10la-source/1LE/*Part*.lean
```

Use the actual generated PartRoot path(s) from your DAG. This script does **not** create independent artifacts or compile jobs; it only creates bounded Lean source modules. For durable shard receipts, compile the chosen shard/root closure with `tools/lean_compile_closure.py` and retain its manifest plus `.olean` objects as an artifact. Its precompiled-manifest mode can reuse exact dependency-closed objects in a later join. Raw44's current example is `im-results/agent16-raw44/assemble_b10la_parent.sh`.

Important limitation: the resharder expects the Raw44 `def cut` / `theorem cut..._checked` structure and a namespace footer. It is not a generic splitter for arbitrary declarations. If your generated OneLE module has a different AST/format, adapt the same principle—split at complete declaration boundaries, preserve imports and namespace, and make each continuation import the preceding shard—rather than applying this regex unchanged.
