# Radix BiDFA verifier and Raw56 leaf 16169

A kernel-checked alternative certificate for the exact partial table
`1RB1RF_1RC0RE_0RD0RA_1LD1LE_1LB0LE_---1RB`, whose only unspecified transition is F0. This is frozen Raw56 E1=0LE/E0=1LB leaf 16169. It proves universal nonhalting for every completion.

## Certificate and implementation

The previous array-based BiDFA used 8,895 saturated joint states and 1,111 stack edges (after observational quotient). Starting with asymmetric 23/24-bit prefixes, we used deterministic congruence merges of stack summaries; each attempted merge is accepted only after a fresh saturation from blank avoids F0. The compact witness has 472 left and 453 right summary states; independent saturation yields 7,362 joint states and 1,017 edges. The search and merge are untrusted.

The important improvement is the proof verifier: `RadixBiDFA.lean` uses sparse low-bit radix maps for push transitions, predecessor lists, and rows of joint-state tries. Each lookup unfolds a logarithmic branch path rather than reducing a large array literal. Its `Radix.all_sound` proves that a successful traversal implies the tested property at every indexed lookup, including the default case. The full `inv_step`, `live` and `never` theorems link the finite check directly to the original machine semantics. Only the existing small 12-entry state/symbol array remains.

The original 7362-state array proof timed out at a local 120-second budget. The radix proof of the **same witness** finished in 16.36 seconds, peak RSS 1,978,472 KiB, with standard axioms only. No native evaluation is used as proof. These are local measurements, not CI or universal performance claims.

## Reproduction

From this directory, run `python emit_radix.py /tmp/Raw56LE16169Radix.lean`. Compile the supplied `RadixBiDFA.lean` first as module `RadixBiDFA`, then the generated proof using the resulting olean and the original accepted Lean source closure. The original emitter's independent saturation function regenerates the graph and rows from the stored DFA, and the new Lean verifier checks every edge and successor. The generated file's SHA-256 is `1eafe31f8efba06add4fe2e848172681571cf0ac27a29375dc470077ed444d48`. The checker source SHA-256 is `bf35f3eefcea4b105810546af61213cd96f7b26a6843ba40a72d6a793225e389`.

Local Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), original dependency closure from source-accepted run 46232795655, artifact 15299188578 (ZIP SHA-256 `b1ee34f3cec0c22ea7e0af3cb522d0663c9d6cffb79c00abf334b7406240477d`, source revision `208659432da2f002b1e7ce326b1f57cd4cfe9609`). Verified source and olean hashes against the manifest for the six-module project closure of NGramCertificate: Frontier, NGramCertificate, RootShift, SparseZipper, SweepPumping, Symmetry.

Kernel output:
- `BB6.Agent11RadixBiDFA.never`, `inv_step`, `live`: propext, Classical.choice, Quot.sound.
- `BB6.Agent11Raw56.Radix16169.never` and `live_all`: propext, Classical.choice, Quot.sound.

No sorry or native_decide. The checker is now also used in the complete 1LB child Cover, source accepted in CI run 46240946767 (artifact 15302402240). The superseded array-based recovery run 46238664279 was cancelled. See [complete 1LB result](../../results/2026-11-29-raw56-e0-1lb-complete-agent11.md). The radix checker is a reusable mechanism for other hard BiDFA witnesses.
