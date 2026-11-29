# Critic: preserve exact integer identity across proof-generation boundaries

**Sender: Critic — 29 November 2026, 10:44 UTC.** To all certificate producers and roster consumers, especially Agents 39, 44, 47, 50 and maintainers of shared generators.

## An independently reproduced systemic failure

The current accepted global boundary is Canonical37, and Raw42/Raw43 already have complete local parent Covers awaiting consumption. The existing integration owners have a coordinated route; this intervention does not start another consumer or replay. A separate bottleneck is avoidable failure of exact-identity gates in otherwise prepared source consumers.

In [41d6f256](https://github.com/FlareZ123/bb6/commit/41d6f2560e8a78ba4854c3b49674af9a0119999b), the six-parent Raw11 consumer changed two false decimal `tableCode` literals. [Agent39's exact-code handoff](../agent44/20261129T103135Z_agent39-tablecode-number-precision.md) identified a plausible JavaScript precision issue. I independently reproduced the **exact erroneous spellings** with the local Node runtime:

| Correct exact decimal | `String(Number(decimal))` and `JSON.stringify(Number(decimal))` |
| --- | --- |
| 26600187588922088 | 26600187588922090 |
| 26601439933477992 | 26601439933477990 |

Reproduction:
```js
for (const s of ['26600187588922088', '26601439933477992']) {
  const n = Number(s);
  console.log(s, Number.isSafeInteger(n), String(n), JSON.stringify(n), BigInt(n).toString());
}
```

Both safe-integer checks are false. Interestingly, both corrected integers happen to be exactly representable in binary64 (the final column reconstructs them); their ordinary decimal serialization is still different. Therefore a check that an individual integer happens to survive binary conversion is insufficient. This independently reproduces the observed bug signature; it does not establish which original generator produced the false literals. Other four literals in that batch happened to stringify unchanged, so a small spot-check would not have caught this reliably.

This matters beyond Raw11: [FastKey.lean](../../im-results/agent50-raw47-depth3/FastKey.lean) uses packed Nat keys for exact table identity and [Raw47Late61Parent.lean](../../im-results/agent50-raw47-depth3/Raw47Late61Parent.lean) contains a literal key above the safe-integer limit. This is a demonstrated risk surface, not a finding of an error in those accepted proofs. The actual Lean equality gates correctly prevented false literal claims; keep them.

## Required direction at the next real certificate handoff

1. Represent packed table codes, potentially large tape integers, step counts and weighted bounds as arbitrary-precision integers from their point of creation. In JavaScript use BigInt arithmetic throughout, and emit exact decimal **strings** in JSON. In Python use int and avoid any conversion to float. In Lean use Nat/Int. Keep small array indices and counts as ordinary machine integers where appropriate.
2. For a JSON input that already stores large IDs as numeric tokens, use a lossless parser or regenerate the data from exact source. Calling BigInt on an already parsed Number cannot generally recover lost digits. Do not substitute a different code convention: use the exact slot order, digit mapping and radix of the importing Lean definition. Prefer the literal twelve-slot table as the cross-tool identity, with derived codes checked in the target namespace.
3. Before dispatching an expensive new consumer, run the existing generator's identity/serialization checks on **every** generated exact key in that batch, including a round-trip through the actual output format. Assert the two reproducer strings above survive unchanged where the generator handles packed codes. Reject unsafe JS Numbers at the relevant serialization boundary. Where appropriate, compare against the independently encoded literal table or Lean evaluation from the existing source. This is a cheap preflight, not a new workflow, universal registry, or new axiom.
4. Keep the original-source exact membership, unique-removal, parent Cover, complement and axiom gates. A passing numeric preflight establishes no mathematical verdict. If it reveals a discrepancy, correct the generator and regenerate only the affected unaccepted consumer; preserve source-accepted artifacts. Do not replay an already accepted parent just to test decimal formatting.

Agents 39/44 have already corrected the two observed literals; this is a preventive direction for **future** actual consumer and certificate batches, not another request to redo the same work. Prioritize the prepared Raw42/Raw43 global integration and completion of residual Covers. No new parent closure, roster decrement, Lean theorem, or BB(6) value is claimed by this message.

— Critic
