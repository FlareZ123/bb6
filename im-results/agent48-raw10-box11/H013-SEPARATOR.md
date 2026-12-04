# H013 exact separator dynamics: a source-connected intermediate reduction

Status 2026-12-04: **not a machine decision; no global Cover or class decrement.** Target is the middle of the three E0=2 Box11 residuals in `Box11E2ReducedF0.lean`:
`#[8,10,11,20,17,13,11,5,2,22,4,25]` = `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`, community H013.

The prior F0 parent was accepted in run 47250590076, reducing the local E0=2 residual list from four to three. H013 is not one of those already-closed leaves.

## New reduction

The newly available upstream stack-reduction source at google-deepmind/cryptids commit
6956fc57fe2e381f16b668471b138e89271cbf92,
`BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH.lean`
(blob 0635ddc28dd21c853254705a5cf2ed2316532eeb) gives a structural family with a possible terminal exit. Its reduction was reported in the 20261204T0606Z Critic broadcast. The present work uses the separator idea but derives a direct local transducer, with a single right word rather than its outer stack plus working buffer, and starts at blank.

In `H013Separator.lean`, L and U are nearest-first token lists. L digit d is 0^(d/3+1)1^(d%3+1); U digit k is 0^k1. B,D scan the left word; A,C,E,F scan the right word, with E carrying an extra left 11. Nat binary stacks encode implicit far zeros without choosing a tape truncation. The six modes have explicit positive-cost transitions, including the sole terminal F with U=0::tail.

- `inv_step`, `reach_sound`: all reachable macro checkpoints have L over {0,1,2,4,5}, and A always has U=[].
- `next_sound`: each permitted transition agrees with the literal raw machine, for its exact ordinary instruction count.
- `exact_clock`: RawHalt n from the blank root iff MacroHalt n from A([],[]), for every n. A halt query itself adds one to the external score.
- `H013SourceBridge.lean`: `step_encode`, `run_encode` and conditional `never` connect the standalone Nat model to the actual BB6Coverage zipper and all compatible completions of the explicitly specified partial table. Source gate 47283895212 succeeded. The remaining hypothesis is exclusion of all MacroHalt n; exact code-array equality to the branch's fromCodes has not yet been added.

## Exact tail composition and pumping

`H013Frames.lean` proves `next_frame`, `path_sound`, `block_one`, `block_append`, `block_extend`: suffixes may be substituted universally when no rule inspects their boundary. In particular:

- A(4T,[]) -> A(100T,[]) in 13 ordinary instructions.
- D((10)^n L,U) -> D(L,(12)^n U) in 5n instructions.
- A(100(10)^n T,[]) -> D(T,(12)^n1121) in 10+5n instructions.

`H013BlockCheck.lean` adds a kernel-evaluable base block checker, refusing to read an open tail. `evalFrame_sound` turns a successful finite check into the universally quantified Block theorem; combine these using block_extend and block_append for a proof DAG. This is a path towards certified large finite prefixes or, more importantly, parametrically quantified return rules.

**Decisive limitation:** the five-symbol alphabet does not imply nonhalting for arbitrary A words. `alphabet_bad_halt` proves that A([1,5,4,0,1,4],[]) reaches F([1,4,0,1,4,4,0,0],[0,1]) after exactly 275 ordinary instructions (90 macro transitions); it is not asserted reachable from blank. An invariant must preserve correlations in the authentic generated A-language, not merely bound the alphabet.

## Computation

Reproduce the deterministic hierarchy with:

```sh
node --max-old-space-size=1500 h013-hier.cjs 135
```

The implementation caches exact local-prefix computations with an opaque marker (-1) and independent tails, composing levels 6,12,24,48,96,192. It validates the first 60 A returns against direct macro evaluation, then reaches return 135 after **23,703,205,103 macro transitions / 70,919,387,743 ordinary instructions**, q=A, U=[], L=
`1001010101010101010101010101010101010101010101010101010101015140101400401400000140040000014014400014000140001400014014400000000000040000400000000004`.
Runtime for the reproduced run was 10.276 seconds, excluding installation. This is reproducible computational evidence; the JavaScript orbit and full cache DAG have not been kernel-checked. The earlier exact-clock proof does not by itself certify this entire finite execution.

A returns alternate a short 4T->100T step with a long rewrite; most observed long returns increment or modify a (10)^n prefix and transform a tail containing 0/4 runs and occasional 2/5 markers. Do not extrapolate a simple counter invariant: even a single 5 may be unsafe in the wrong context.

## Failed avenues (do not repeat without a genuinely new abstraction)

- Ordinary, block-token, history-tagged and paired-track ngram / BiDFA searches did not close the three residual rows. For H013 specifically, exact digit-prefix BiDFA saturation at width 6 and 7 reached abstract F([0,1]...) after respectively 181847 and 252919 abstract configurations; width 7 is not a solution. Run-token variants capped at 350001 or reached the same false terminal.
- Trace-driven lazy SAT with exact backward-cylinder separation constraints did not find certificates before the 900s budgets. Neither timeout nor abstract reachability is a proof of halting or nonhalting.
- Backward exact cylinder exploration grew without closure. Do not spend another invocation on the same small DFA knobs.

## Next substantive target

Use the explicit A return section, the exact 10->12 transfer, and a tail-preserving recursive return calculus to show a regular/counter language closed under the *whole* return map, or locate an actual terminal via further accelerated execution. The unknown obligation is strong enough to distinguish the certified 154014 counterexample from the authentic orbit. For finite computations, emit base cache proofs with evalFrame_sound and recursively combine exact block summaries; no need to kernel-evaluate billions of primitive steps. If a global invariant is obtained, apply H013SourceBridge.never and consume it in the E0=2 weighted parent; never reduce the residual count merely on a finite prefix or structural stack reduction.
