# Raw37 B62-to-AR bridge (intermediate)

This is a variant-specific return lemma for the M37 transition table.

The generated Lean target is:

```lean
run M37 (18*p + 256)
  (boundary 1 true (U 5 p) (S 6 :: S 2 :: []))
  =
  some (boundary 0 true (U 3 4 ++ U 5 (p+2)) (S 6 :: S 2 :: []))
```

Equivalently, a low B-state with no 644 triplets and tail `62` reaches the AR family with four leading 3-blocks and two additional 5-blocks. The exact primitive cost is `18*p + 256`.

`generate_raw14037_bzero.py` symbolically derives a finite sequence of 73 `stepL/stepR/sweepL/sweepR` certificates from the M37 table. The hard-prefix workflow compiles this generated theorem and audits its axioms alongside the hard-prefix theorem.

**Scope:** this is not yet the missing H-to-B62 bridge and does not by itself close the root-to-invariant argument. Its intended use is composition with the existing low-B AR route family. Keep it in `im-results/` until the complete return composition is established.
