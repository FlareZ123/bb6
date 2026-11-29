# Raw0 F1=0LF: complete five-hole cylinder

**Locally kernel-checked on Lean 4.36.0-rc2 using source-accepted Raw133 dependency objects.** The exact table `1RB0RC_0LA---_1LD---_1LE---_1RF---_---0LF` satisfies

`BB6.Agent34F344F1.F1LF.closed : ∀ m, compatible F1LF.table m → WeightedBound 7014 m`.

This closes all 25^5 = 9,765,625 literal completions. Root cut has zero residuals. Axiom audit: [propext, Classical.choice, Quot.sound]. The full proof is generated source, not native_decide. 839 splits; 14,718 side-cycle leaves, 4,166 final-hole leaves, 414 difficult leaves (335 ngram, 78 block-stack, 1 direct counter). All 86 generated modules compiled (29 certificate modules; 49 lower cuts; 7 intermediate cuts; root). Root source SHA256 5008da386c1354cf22bc64b5404fba6a5f75be57a231e598930796c0b3bd0878.

## New direct counter theorem

The one-hole machine `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LF_1RC0LF` (ID 140) defeats ordinary run, block, n-gram and phase-residue abstraction searches. F1LF140.lean proves nonhalting for *every* compatible completion, using a parametric binary-digit grammar. Its return state F has empty left zipper, right word 0 1111 0^n R, where R is either 11, 1111, or a sequence of digit words 11011/111111 with arbitrary zero gaps followed by a terminal. Starting from blank, the seed occurs at step 41. A forward scan consumes arbitrary zero gaps, the first zero digit flips to a one, and all carried one digits reset on the backward sweep with gap increased by one. Both terminal cases expand to a valid word; the leading gap increases by one each positive return. The grammar is closed for all gap lengths, by induction, rather than an empirical extrapolation. `Counter.never` uses only [propext, Quot.sound]. Source SHA256 2d8e90a3036fec1a1ea52701e77fd0dff74a145e3b5037ef8a13fff353a628db.

## Reproduction

Use the exact dependencies/tools described in ../agent34-f344-f0/README.md and ../agent34-f344-e1/README.md. Run `python discover.py data tools`, then `python emit.py generated data tools`. Copy F1LF140.lean into generated. Compile F0CutBase (and its existing E1 dependencies), F1LF140, then F1LForder.txt in order, or use F1LFlevels.json for same-level parallelism (two workers for levels 0/1 and sequential for 2/3 on 5.8GB). Source checked locally with the supplied Lean toolchain, exact pinned dependency artifact, and standard axioms only. Independent source CI and insertion into the Raw0 rooted frontier are still pending; no global decrement is asserted.
