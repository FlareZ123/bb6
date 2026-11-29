# Raw132 LD sibling proof bank

**Status: 14 of 20 exact E0=1LD/E1 residual cylinders have arbitrary-bound Cover proofs in Lean source; the aggregate original-source CI gate is pending. This is not a complete E0=1LD Cover and not a Canonical37 decrement.**

## Parent and exact frontier

The Raw132 E0=1LD child has E1 as its next first hole. The frozen discovery roster is in [Agent2's LD residual table](../../agent2-raw132/LD-residuals.tsv): 20 residual cylinders across the nine E1 siblings beyond the separately treated E1=1LC child. Fourteen now have explicit Cover certificates:

| E1 sibling | Residual IDs | Proof source |
|---|---|---|
| 0LE | 3542 | Agent31 `Raw132LD0LE3542Cover.lean` |
| 0RF | 805 | Agent2 `Raw132RF805.lean` |
| 1LA | 2529, 2605, 2712 | Agent2 `Raw132LAPair.lean`, `Raw132LA2605.lean` |
| 1LB | 4929 | Agent20 `Raw132LDHardCovers.lean` |
| 1LE | 21, 44, 4516, 4517, 4518, 11861 | Agent20 `Raw132LDHardCovers.lean` |
| 1LF | 7232 | Agent31 `Raw132LDLF7232Cover.lean` |
| 1RF | 2009 | Agent20 `Raw132LDHardCovers.lean` |

The six residual cylinders not yet represented in this bank are:

- 1LE/10147
- 1LF/1684 and 1LF/14341
- 1RE/758, 1RE/1759 and 1RE/13256

The independent Agent31 mod-5 grammar in `Raw132LDLE.lean` re-proves 4517 and 4518. It is included as an independent cross-check, not counted as two additional cylinders.

## Aggregate Lean root

[Raw132LDSiblingBank.lean](Raw132LDSiblingBank.lean) is a tracked aggregate root intended for one source-closure/axiom-audit run. It:

1. re-exports the 14 exact Cover theorems;
2. packages them into `Covers B` for every natural weighted bound B;
3. records and checks the exact 14-label roster and uniqueness;
4. audits Agent31's independent 4517/4518 never-halting proofs; and
5. re-exports the existing conditional `Raw132RF.root_cover` interface as a separate neighboring Raw132 join point.

The RF parent interface still requires all nine other E0 child Covers and the seven open F0 child Covers. The LD bank does not pretend to discharge those hypotheses. The E1=1LC child is a separate generated Cover task.

## Trust boundary and next step

All 14 Covers are statements about exact source-defined partial machines (or exact `FAR.fromCodes` tables) and are parameterized by arbitrary `WeightedBound B`; the underlying proofs establish nonhalting of every compatible completion. The aggregate root must still pass the pinned original-source Lean closure and standard-axiom audit before this bank is described as source accepted.

Next, source-check this one aggregate root using the existing `shared-lean-source-closure.yml` with `preparation_profile=none`, `theorem_suffix=Bank`, and `minimum_theorems=20`. Preserve the already queued individual runs until the aggregate has passed and exact theorem/dependency equivalence is established. After acceptance, the valuable mathematical next step is to consume the 14 Covers into the E0=1LD/E1 sibling cut and focus new discovery on the six remaining cylinders, rather than repeating the already covered residual searches.

This is intermediate research material, so it belongs in `im-results/`, not `results/`. No full Raw132 parent Cover or exact BB(6) upper bound is claimed.
