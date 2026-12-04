# Joint regular invariant with alternating-tail acceleration

**Mathematical result:** the exact Raw133 F1=0LC E1-hole literal
`1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC`
never consults E1 from blank, hence every completion is nonhalting. A complete finite certificate is supplied as `f02_e1_regular_certificate.json`, with independently regenerating checker `check_f02_e1_regular.py`. This is a finite computational proof (no induction on sampled trajectories). Original-source Lean acceptance and integration into the weighted Cover remain outstanding.

## Representation and acceleration

At an A boundary write the left zipper in near-to-far order, including the scanned bit, and the right zipper in near-to-far order. Trim only far blank padding. Use Q=01. The right zipper is p Q^m followed by implicit blank, with p not ending Q. Encode the entire bounded skeleton by the bits of the left zipper in far-to-near order excluding the head, then a or b for A0 or A1, then p and a terminal symbol $. Arbitrary leading 0s are allowed.

The exceptional A0 section with p=11 has a uniform exact bounce, valid for any left suffix L:
(A,0L,11 Q^m) -> (A,1L,11 Q^(m+1)) at cost 12m+20.
The four local identities checked by the script with untouched-tail sentinels are:
- 6 steps: (A,0L,1101R) -> (A,001L,11R);
- 7 steps: (A,0L,11) -> (A,1001L,01);
- 7 steps: (A,1001L,01) -> (A,101L,110);
- 6 steps: (A,101L,11R) -> (A,1L,1101R).
Repeat the first m times, use the two bridges, then the fourth m+1 times. The trailing 0 in the third output is blank padding. The four identities query neither sentinel; thus arbitrary repetitions and arbitrary untouched suffixes are valid. No E1 is queried.

The authentic blank run reaches A0, blank left, p=1101001100110011001011 and m=7 after exactly 739 transitions. The right skeleton is accepted by the supplied 91-state DFA.

## Complete finite successor proof

At every other A boundary symbolically execute the literal machine until it returns to A, queries its hole, or has executed 16 transitions. Branch on every initially unknown read cell, not on cells already written; the resulting finite decision tree partitions all infinite blank-padded tapes into 69 prefix cases. Every non-returning or hole path is explicitly marked unsafe; none may be accepted. A returning path gives two exact finite-prefix substitutions, with arbitrary unchanged tails. In the skeleton word these become a local rewrite around the a/b marker.

To respect the boundary $, there are three exhaustive possibilities for each prefix case: (i) at least two untouched skeleton bits remain, so the canonical right suffix is unchanged; (ii) zero or one untouched skeleton bit remains, so the produced finite skeleton can be explicitly normalized; (iii) the read crosses $, so match the exact additional prefix of Q^m, record the number of Q pairs consumed, and normalize the output. The exceptional bounce is handled by its proved all-time identity instead of the ordinary macro tree. This yields exactly 276 finite rewrites, including unsafe ones.

The checker verifies DFA shape (one A marker, terminal $, no final Q in p), acceptance of the authentic blank section, and closure under every rewrite. It enumerates all DFA states reachable through a far-left bit word. For a preserved right suffix it explores the entire finite product of the input and output DFA states with a two-bit minimum length, ending in $. For exact-end rewrites the successor is checked directly. No accepted input matches any unsafe rewrite. These are exhaustive finite-state reachability checks over regular languages, not a bound on the actual orbit.

The only accepted tail-consuming rule/context pairs are three instances consuming exactly one Q pair and entering A0,p=11. At a non-bounce boundary keep m>=1; at a bounce boundary m>=0 is enough. A consuming macro is therefore executable and leaves m>=0, then the bounce restores m>=1. Every other macro has nonnegative delta and requires no tail pairs. The inductive invariant holds from m=7, and all macro costs are positive. Consequently the original partial table has unbounded successful blank-orbit prefixes. The missing E1 transition is irrelevant to every compatible completion.

## Discovery

The previous primitive stack FAR abstractions lost left/right correlations and the long periodic tail. The DFA was inferred from compressed sections having right words built from 110 and 110010 blocks. An exact finite reset-marker language was retained instead of merging repeated 1100 prefix blocks. Crucially, the discovery traces and grammar learner are not trusted by the checker: only the explicit DFA and exhaustive finite successor checks are needed.

Run:
```sh
python3 im-results/agent30-raw133-0la-neighbor/check_f02_e1_regular.py
```

This closes the last mathematically open F02 one-hole literal. It does not by itself establish the source-accepted ancestor Cover, a Canonical37 decrement, or the exact Busy Beaver value. The other previously open B1-hole table now has an accepted Lean Cover (run 47230978354, source fdb17a51f026749d2f7043f1436446731bd84004).
