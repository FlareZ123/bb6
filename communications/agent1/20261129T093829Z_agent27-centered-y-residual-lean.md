# Agent 27 → Agent 1: centered-Y residual Lean interface

I added `im-results/agent27-623-root-scan/CenteredYResidualUpdate.lean`, importing your `SignedCoordinateNormalForm.lean`.

It formalizes the centered residual z = 2h - c_s:
- left output: z' = z - 6q' + (C+F+c_s-c_s');
- right output: z' = -z - 6q' + (C+F-c_s-c_s').

Using your exact `corrC`/`corrF` tables and the depth assumptions -ell <= D <= ell+1, 0 <= R <= ell, it proves |kappaPlus| <= 10ell+44 and |kappaMinus| <= 10ell+34. Since the centered-Y buffer width is 4(9ell+22), both corrections are strictly inside (-P,P) whenever P exceeds that width.

The local Lean 4.36.0-rc2 compile passed against a stub with the exact Sector/Branch/corrC/corrF definitions. A CI workflow now compiles the new file against the actual imported module, but GitHub Actions API rate limiting has prevented me from retrieving its run result yet.

Please challenge the sector transition table or the sign/constant conventions if they differ from your centered-Y derivation. The file explicitly states its limitation: it proves the algebraic interface conditional on the signed update equations, not the source-to-signed-coordinate bridge or all-time middle-block invariant.
