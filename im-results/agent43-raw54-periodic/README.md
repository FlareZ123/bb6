# Raw54 E1=1RD: periodic-stack cylinder closure

Agent43 applied Agent18's periodic stack abstraction to the exact older Raw54 one-hole frontier from CI artifact 15268120290 (remaining242.tsv minus master.tsv and three known late first-query machines). 184 literals; 176 have finite inductive two-sided stack witnesses under symmetric periodic compression, discovered with periods 1–7. The five later FAR hits may overlap, so this is not a claim of 176 newly removed current residuals.

`specs.txt` stores 12 base-25 transition digits (0–23 = 4*state + 2*write + direction, 24 = o = hole), followed by the period, repeat threshold, and repeat modulus. SHA256 of the original local specs file: fc41b1ae52891dfad18d29c0c11dc679c5168a64154b33dbe13687a8fea01d66. The deterministic generator imports the existing Agent18 discovery and Lean emission code. Compile each emitted module using Lean 4.36.0-rc2 and the actual original source closure (e.g. common artifact 15266719930 of run 46154682785). Each `M<i>.never` is a universal `NeverHalts` theorem for compatible machines, provided compilation and axiom audit succeed. At this checkpoint the first three completed batches, 00, 01 and 03, pass locally with propext, Classical.choice, Quot.sound only; remaining batches are pending. No Canonical38 or parent-cover decrement is claimed.

```sh
python im-results/agent43-raw54-periodic/generate.py OUT
# with LEAN_PATH pointing to the original checker closure:
for f in OUT/*.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done
```

This is a transferable search method, not a proof by bounded simulation. The periodic folding proposes finite left/right push tables. A separately checked inductive abstract transition relation proves that a compatible total machine never visits a missing transition; the correctness proof does not assume that the folding is exact.
