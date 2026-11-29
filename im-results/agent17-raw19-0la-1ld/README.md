# Raw19 C1=0LA / A1=1LD

Exact root `1RB1LD1RC---0LC0LA------------------`, cut 4, seven holes. Target `BB6.Agent17Raw19LaLd.cover` at weighted bound 30,000. The root is a distinct canonical fresh-state child; its literal mass is 6,103,515,625, multiplied by three at the C1=0LA parent.

Discovery at limit 994: 56,117 unresolved, 491,379 last, 1,714,873 cycle, 67,840 closed-state, 101,320 split nodes. Respective masses 26,001,825; 24,568,950; 5,258,802,800; 271,700,000; 522,442,050. These sum to 6,103,515,625.

Preset 0 classified 55,722; preset 2 another 42. Two of the remaining 353 are first-hole arrivals at 1,033 and 1,186 live steps, each with one hole. The other 351 were closed by 125 count and 226 phase-gram recipes. All recipes replayed successfully at cap 100,000; after quotient compression they use 30,977 joint states in total (largest 709). **All candidate leaves have dispositions; the full original-source Lean proof is not yet accepted. All 351 hard nonhalting theorems and both delayed covers have now independently compiled locally (22 batches, 353 theorem audits, each with exactly [propext, Classical.choice, Quot.sound]).**

`recipes.tsv.gz` is a deterministic gzip archive (uncompressed SHA256 2cc897094d8c85b2f7b89f1165dfbb1a9dbc53fb0c475f21a82446d5675901fd). Reuse the 1LA replay runner, with the replacements documented in replay.sh. The same sound MixedListCut checker is used, with separate namespaces and exact root table equality. Do not count this as a Canonical37 decrement.

[Raw19LaAssembly.lean](Raw19LaAssembly.lean) composes the eleven previously accepted child Covers with precisely the five missing child bounds at a common T >= 1000, including the root halt choice and unused-label quotient. The conditional theorem compiled with standard axioms only; it does not assert the five hypotheses.
