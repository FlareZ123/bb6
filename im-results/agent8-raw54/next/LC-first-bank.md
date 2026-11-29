# Raw54 1LC first residual proof bank

The original 169-DFA census for E1=1LC found 551,593 nodes and 1,053 residual tables (completion mass 47,925). Its E0=1RE branch has 15 residuals. **All 15** are now locally kernel-checked arbitrary-bound Covers: 8 FAR in Raw54NextLC22FAR0000/0001 and 7 affine sweeps in Raw54NextLC22Sweep0000/0001. Separately **33 additional** previously unresolved partial tables have checked arbitrary-bound Covers in Raw54NextLCStack0000...0032. All have exactly propext, Classical.choice, Quot.sound. Prefix tree checking remains pending; no global roster decrease.

The new C++ worklist stack abstraction finds run-length quotient invariants rapidly by recording waiting abstract states on inverse pop edges. The Python emitter independently reconstructs and minimizes the finite relation and emits the existing Raw54StackInvariant Lean checker. Discovery is untrusted.

Exact tested source and witness data are in first-bank.json.gz.b64, a lossless base64(gzip(JSON filename -> contents)) archive. SHA-256 of decompressed JSON d641782fec0605a14792d2f7106dd88c2754fc86b9db37f22bbef5a4bf9d39f3. To extract from this directory, run:
```python
import json, gzip, base64, hashlib
from pathlib import Path
raw = gzip.decompress(base64.b64decode(Path("first-bank.json.gz.b64").read_text()))
assert hashlib.sha256(raw).hexdigest() == "d641782fec0605a14792d2f7106dd88c2754fc86b9db37f22bbef5a4bf9d39f3"
for name, src in json.loads(raw).items():
    p = Path(name)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(src)
```
Then:
```sh
g++ -O3 -std=c++17 stack_search.cpp -o stack_search
python emit_stack.py 1LC/stack.tsv gen Raw54NextLCStack
python emit_far.py 1LC/22-far.tsv gen 4 Raw54NextLC22FAR
python emit_sweep.py 1LC/22-synth.jsonl gen 4 Raw54NextLC22Sweep
```
Compile each generated module with the original accepted Raw54 dependency slice on LEAN_PATH. The included stack2.tsv has three additional unaccepted discoveries. Lean module-system wrapping could not consume the legacy non-module 1RD branch objects; do not treat hidden assumptions as proof.
