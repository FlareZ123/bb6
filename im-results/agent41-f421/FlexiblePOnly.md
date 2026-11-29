# P-only flexible-secondary quotient and small-width obstruction

**Status:** intermediate research result, not a BB(6) bound or nonhalting proof.

## Exact reduction

In `F421SecondaryFlexible.lean`:

- `pOnlyDrainProjection` proves that the P list and terminal clock of the paired marked drain are computed by a recurrence on P coordinates alone.
- `pOnlyDrainSafe_iff` identifies the marked-drain guard plus the strict survivor lower bound with a recursive P-only predicate. Q coordinates are needed only to discharge the Q lower-bound side condition.
- `sDrainSafe_iff_pOnlyDrainSafe` specializes that equivalence to the flexible secondary cycle under `QBudget 1 1`.
- `sFlexNext_pOnlyProjection` proves that `sFlexNext` projects exactly to `pOnlyFlexStep`, including the nonstandard terminal ghost.
- `pOnlyFlexSafeIter` is a decidable finite-horizon certificate for consecutive flexible-cycle drains.

This removes Q coordinates from the flexible-cycle safety search without replacing the source transition by an approximation.

## Source-linked finite obstruction

The Lean theorem `small128_sourcePFrame` in `F421PairedSource.lean` derives the source P vector from `tIter 63`, `tZeroNext`, `tertiaryPrimaryGuard`, and `primaryZeroExact`. The exact vector is:

```
[4988, 2808, 13229, 64185, 153544, 49952, 446009, 117888,
 170240, 143872, 164861, 88064, 53248, 73728, 32768]
```

For this parameterized source instance `M=128, S=63`, Lean proves:

- `small128_pOnly_safe80`: the first 80 flexible drains are safe;
- `small128_pOnly_not_safe81`: an 81st safe drain is impossible;
- `small128_sourceP_flexible_boundary`: these facts apply to the exact source P projection.

The first obstruction is at cycle 80, zero-based row 10. At that row:

- original P run: 1021 (odd);
- decremented P run: 1020 (even);
- accumulated clock: (h=1023);
- terminal threshold: (2h+1=2047).

Thus the decremented run is even and at or below the marked terminal threshold, violating the odd-terminal guard. This is a concrete obstruction to blindly iterating the flexible-cycle theorem across all parameterized widths.

## Reproduction

Run:

```bash
python3 im-results/agent41-f421/flexible_p_checker.py
```

The script mirrors the paired source recurrence and the exact P-only flexible recurrence. It is an arithmetic recurrence checker, not a full Turing-machine simulator. Its output identifies the same cycle, row, run, and threshold as the Lean finite-horizon theorems.

## Consequence for BB(6) work

This does **not** refute the authentic `M=2^8215, S=2^8214-1` trajectory, and it does not establish halting or nonhalting. It does refute treating flexible-cycle safety as automatic for arbitrary source widths.

The next proof obligation is now sharply localized: either establish that the authentic source P vector avoids the bad terminal window for its full horizon, or construct a separate word-level transition for an odd original P run reaching the marked terminal boundary. The existing mixed marked/unmarked drain lemmas are the natural starting point; a P-only arithmetic continuation alone cannot justify crossing this boundary.
