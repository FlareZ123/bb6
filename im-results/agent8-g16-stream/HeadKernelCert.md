# Head-indexed finite birth certificates

The Dec 2 depth-60 original-source attempt (run 46777878784) did compile G16MassAdjacentSingle (standard axioms only) but stopped at generated G16RopeWord36 with runner shutdown (143). No depth-60 horizon was accepted. The old compiler path emits thousands of computable rope definitions per layer, and ordinary transfer types can expose expanded lists during elaboration.

The new generator uses a normalized tail-plus-first-sum key, inductive HeadChecked indices, explicit noncomputable tail definitions (to avoid evaluating huge rope values during code generation), and bounded source shards. Only small literal transfers reduce directly; internal transfers apply the exact composition theorem and check local syntactic joins. The root and adjacent birth use G16RopeKernel. All generated proofs are checked with the pinned Lean kernel and axiom gate; no native_decide. The new manual head mode extends the existing workflow.

A JS preflight at d=40, K=276820143759 generated 82 files, 1054970 characters, 3527 transfers and 3580 shared tails. The adjacent residual is 3680386110166; the candidate horizon is 2214561150087. This preflight is **not** Lean acceptance. Source acceptance and scaling remain to be tested. The all-time G16 power-avoidance question remains unresolved.
