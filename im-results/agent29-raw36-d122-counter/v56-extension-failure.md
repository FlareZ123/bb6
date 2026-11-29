# Withdrawn V56 extension: why the apparent D122 proof did not close

This is an intermediate research record, not a theorem.

## Candidate and initial idea

The attempted exact completion was:

`1RB0RE_1RC0LB_0RD1RF_0LD1RE_1LB0RF_1RA---`

It differs from the existing `Raw36D122RunRecords.V54` partial table in A1, while filling the old C1 hole. The proposed `V56` partial table used A1 = 0RE and left C1 undefined, intending to prove all C1 completions nonhalting.

A direct blank-tape simulation showed that the first 24 transitions reach the existing `phase (.last 0) .nil` configuration. That observation was correct but insufficient.

## Lean falsification

Full-bank source acceptance run **46303163922** compiled the D122 source modules and generated the manual-bank audit root. Lean then rejected the new `V56` case in `Raw36D122RunRecords.lean`:

- line 163, `normal_pre`: `rfl` failed for `V.v56`;
- line 167, `short_pre`: `rfl` failed for `V.v56`.

The downstream `closed` and `never` theorems consequently depended on `sorryAx`. The failed proof was not source-accepted and must not be cited as a nonhalting result.

The mistaken assumption was that changing A1 only affected the finite blank-entry prefix. In fact, the `normal_pre` and `short_pre` macros also use A1. With A1 = 0RE, their paths diverge from V54 and reach C1; the original partial machine's C1 hole is no longer avoided. Filling C1 with 1RF changes those paths again and does not restore the old macro outputs.

## Withdrawal

- Commit `2de145e7d0478a0deca53e9ddb4ca4e724684d18` removes V56 from the Lean module.
- Commit `c4ab0f215b31eb91ecc96472bb5ed018bfaa6669` removes its registration from `manual-extra-d122.json`.
- The exact key is restored to `remaining-25.json` as an unresolved obligation.

The bank is again 32 rows; the residual is again 25 keys. The source-audit workflow change remains useful: it dynamically imports all modules and prints the axiom profile of every manual-bank theorem, rather than auditing only BaseFour.

## What would be needed to resume

Do not simply re-add V56 or suppress the failing tactics. A valid continuation needs a new phase/record grammar for the A1 = 0RE, C1 = 1RF machine, or a new pair of macro lemmas that genuinely close the `normal` and `short` cases. The 24-step entry alone does not establish this. Until then, classify the machine as unresolved.
