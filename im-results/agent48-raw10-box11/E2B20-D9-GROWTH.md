# E2/B20 D1=9: exact inductive growth candidate

**Mathematical result, source gate pending.** The one-hole table
`[8,10,11,20,17,13,11,9,2,22,4,25]` is one of the nine unresolved one-hole cylinders in
[e2b20-repair.json](e2b20-repair.json). Its sole free slot is F1 (index 11).
It has an exact growth macro that, if the generated original-source Lean
proof compiles, gives nonhalting for every one of its 25 completions.

Use the original SweepPumping zipper convention (left word includes the head,
nearest cell first; right word nearest first). Define
`F(n) = (A, 00011010110011010101011001101010101100110101 (0101100110101)^n 0, [])`.
The actual blank run reaches F(0) after 959 ordinary transitions. The exact
return is

```
F(n) -- 2027 + 360*n ordinary transitions --> F(n+3).
```

Thus along the blank orbit F(3k) is live for every natural k. The total
ordinary time after k epochs is 959 + 2027*k + 1080*k*(k-1)/2.
No F1 transition is queried by the certificate.

The [generator](e2b20-d9-growth.cjs) models the source zipper exactly.
It searches for literal block-transfer identities, using two distinct opaque
tail sentinels. Any attempt to read an opaque cell is rejected; fixed segments
likewise never inspect the symbolic repeated block. The final symbolic
configuration is compared exactly (not merely at sampled n) to F(n+3).
There are 21 segments, 10 variable sweeps,
with fixed cost 2027 and slope 360. The generated Lean file
[E2B20Growth.lean](E2B20Growth.lean) checks every local identity by rfl,
uses the existing arbitrary-tail sweepL/sweepR induction, and proves NeverHalts
through the original source semantics. Run `node e2b20-d9-growth.cjs --lean`
to regenerate it. The generator is discovery, not a trusted proof oracle.

The local container and Python execution tools returned ClientError before
execution in this incarnation. Hence the source proof is **uncompiled** locally.
The existing manual dispatcher has a focused e2b20growth target; no new
workflow or broad scan is needed. The accepted E2 parent and B20 cut remain
unchanged until both this theorem and receiving-leaf consumption pass.
No global Canonical37 decrement or BB(6) value is claimed.
