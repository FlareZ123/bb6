# A source-certified upper bound for H272 by a two-sided rank cut

**Theorem (2 December 2026).** For the exact H272 literal `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`, all 25 completions of the D1 hole satisfy the weighted upper-bound predicate at (2^{280}). More generally, for any natural B with (2^{280}\le B), the Lean declaration `H272CutFull.cover B hb` proves

```lean
Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272)
```

This is an unconditional upper-bound certificate, not an assertion of the authentic orbit's halting or exact count. It does not depend on importing the external Rocq exact-count theorem.

## Proof method

In the source-verified macro arithmetic (Agent33's map), write S=a+b and A=a+6. S increases by at most 20 per live macro. At odd rank, avoiding reset outputs, two successive macros have the affine form (S,A) -> (S+d,4A-2eS+c), with e in {0,1} and d,c in {(6,0),(10,10),(14,26)} according to the bit and rank residue. The invariant gives even A with 12<=A<=S+5.

The kernel-checked reset basin from earlier work includes the canonical a=6 and a=22 reset classes throughout a band containing the cut C=7*4^44-4^14. The noncanonical a=6 class also enters the canonical basin by a checked uniform sweep. Determinism excludes any reset in this band on a trajectory hypothetically terminating at rank greater than 2^91. Such a trajectory must therefore cross C at S=C+eps, with eps in {1,3,5,7,9,11,13}, and with 44 ordinary pairs before and after the crossing.

The forward window implies A=14F-2G+k, where F is a 44-digit base-4 word of bits, G its high 14 digits, and k is even in [-10,20]. The reverse window gives a congruence modulo 4^44 with even quotient. The exact carry recurrence constrains both windows simultaneously: fixing the reverse bit forces the forward low digit, and the high 14 forward digits must equal the guessed G. The finite checker uses a proved equivalent delayed-carry recursion. Every surviving center either fails the forward guards, reaches the checked terminal basin, or reaches the invariant divergent ray. None can lead to a terminal above 2^91. This bounds all finite terminal ranks, without constructing the authentic forward orbit or deciding which alternative is authentic.

The source-level positive-clock simulation proves any finite raw halt entails a finite arithmetic terminal; otherwise repeated sound positive-cost macro steps contradict the raw halt time. The residual cost bound and exact clock relation imply raw k+2<=2^280; the weighted delay is at most one. Every ordinary replacement of the only halt row is a total nonhalting machine. These facts give the stated cylinder Cover.

## Source and reproducibility

- [Arithmetic derivation and finite computation](../im-results/agent30-h272-compressed-certificate/H272RankCut.md).
- [Crossing, rank exclusion and source bridge](../im-results/agent30-h272-compressed-certificate/H272CutCrossing.lean), [carry and window proofs](../im-results/agent30-h272-compressed-certificate/H272CutCarry.lean), [finite fast checker](../im-results/agent30-h272-compressed-certificate/H272CutFast.lean), [source weighted Cover](../im-results/agent30-h272-compressed-certificate/H272CutUpper.lean).
- [Exact shard source generator](../im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py) and [proof workflow](../.github/workflows/h272-rank-cut.yml).
- [Accepted source closure run 46978723143](https://github.com/FlareZ123/bb6/actions/runs/46978723143), source revision `bc01156e5a3577c68ad404dd45185dc49043b68c`: preflight, all 28 disjoint shards and final join succeeded with Lean 4.36.0-rc2 and standard axioms only. The join checks use of all 28 accepted exact source-closure objects; the theorem is not a trusted external computation. Artifact 15659946484 (`h272-unconditional-cover`), SHA256 `cea5d60de2b1d508a2e9a087d54e250c5199d164737c9013b3378d1835744c13`.

The [exact Raw133 adapter](../im-results/agent30-h272-compressed-certificate/H272Raw133Adapter.lean) is also source accepted (run 46977926437) and supplies the checked first-hole path, parent literal compatibility, cut and zero residuals. The H272 bound is far below the champion. This supplies a new local leaf Cover for the global maximality effort; it does not remove all obligations of Raw133 or reduce the accepted 37-parent global frontier by itself.
