# Counted terminal short-pair elimination

**Status:** accepted full-source Lean audit [47468611277](https://github.com/FlareZ123/bb6/actions/runs/47468611277), source [PairedGapShortPair.lean](PairedGapShortPair.lean) at `9d684f550acca918a4f0af9fe6f85e361aeca07d`. No selected-literal verdict. The initial elaboration failed only at the arithmetic side condition, fixed before acceptance.

Write X=01, G(a;gs;b)=1 S(a;gs;b), S(a;gs;b)=X^a 1 followed by each X^(g+2)1, then X^b, with nearest-first lists. For a terminal positive gap pair with actual lengths [2,b+2], b>0, the D-phase left word is X² J X^b 1. Let the terminal B carry on X^b 1 return phase p, run X^m after its initial 1, and cost c (see [BoundaryCarry.md](BoundaryCarry.md)). Then:
- If p=A, m>=4, D exits C on S(6;[4];m-4) in c+16m+158 ordinary moves.
- If p=B, D exits A on G(6;[];m+2) in c+16m+118 ordinary moves.

Both are counted exact primitive-run equalities for **every** exterior right word. Thus for arbitrary preceding positive offsets gs, launch and left sweep cost 3+leftCost(gs), then the terminal pair is removed at the stated cost, with all revCodes(gs)++finish still untouched. The theorem names are shortPairD_all_audit and shortPair_section_audit. No hypothesis about gs or bound on b is needed. The proof composes four D/F left moves, five J moves, the terminal carry, counted J continuation, and counted 0011 scan. All source-gated; standard Lean axioms only.

The special pair [2,6] on the authentic RD seed A occurs immediately after the first short negative normalization. Its safe elimination is now a general theorem, not an extrapolation from that literal trace. But this does not prove that more general reentries never hit F1.

## Failed candidate language

The conjecture that every positive gap is >=3 or is 2 immediately followed by 6 is NOT closed under complete B sections. Exact integer recursive evaluator (same primitive transition identities as PairedGapAlgebra) gives the following prepared double-led B0 cases with blank right, with all gaps written in actual lengths and initial tail 0:
- RD: [2,6,7,2,6] -> [3,2,51,12], tail 59, cost 19699.
- LB: [2,6,5,2,6] -> [3,2,35,23], tail 52, cost 15637.
These are computational observations, not accepted Lean theorems; no claim of blank reachability. Multiple pairs require correlations beyond local adjacency. A promising next route is exact repeated reverse-gap3 scans with a quantitative reserve, then a short-reserve transition that preserves authentic motif correlations.
