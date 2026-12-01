# Periodic gates before the response settles

## Main theorem (Lean accepted)

The exact five-state periodic spectrum from PeriodicGateSpectrum.md required the newly installed ordinary run to be periodic. This is unnecessary for a slightly wider gate window.

For f_s(x)=floor((x+s)/2)+(2 if even, 5 if odd), the difference inequality
2|f_s(x)-f_s(y)| <= |x-y|+5 holds for every x,y,s>=0.
Hence, given a grouped word of H active carries and initial digits x,y<=M<=2^H, their final distance is at most 5. This is a uniform diameter bound, independent of the grouped parameters.

Let L be any lower-envelope start with L+4<=M. The map g_s(L)=ceil((L+s)/2)+2 sends the five-state interval [L,L+4] bijectively to [g_s(L),g_s(L)+4]. Thus after H phases the arbitrary trajectory is within distance 5 of both endpoints of the transported interval; it lies in [L'-1,L'+5], with a negative lower endpoint clipped to zero. This argument does not require the actual response to be periodic, nor that its state repeats at a period boundary.

Moreover the expanded seven-state interval is invariant under every next phase: if L-1<=x<=L+5 then g_s(L)-1<=f_s(x)<=g_s(L)+5. Put p=(L+s)%2. At an outgoing carry (x+s even) the post-state lies in [g_s(L)-p,g_s(L)+2]. If p=0, this is exactly the original three-state active spectrum; if p=1, it includes two extra endpoints.

Let q be the parent gate before this grouped input, so q'=q+s+6. Put B'=q'-g_s(L). Every outgoing child gate lies in the interval

    [B'-2, B'+p].

All grouped prefixes satisfy the corresponding guard theorem, by induction using seven-state invariance. If g_W(L)=L for a repeated period W of mass S, all future guards are translates of the same interval list by n*S. This holds for *every* response initially inside the expanded envelope, even when it is not periodic. From any bounded initial response, test at most H active phases explicitly, rotate the repeating parent word to the attained phase, then use the guard for the infinite remainder. A transient parent prefix must still be handled separately.

Formal proof:
- G16LongEnvelope.lean, [CI 46543802474](https://github.com/FlareZ123/bb6/actions/runs/46543802474), 3e6c5c4c3503da923c517299968cb8fc4c4a191a: cap_close, word_window, near_window, extended_state_spectrum, extended_gate_spectrum.
- G16TransientExclusion.lean, [CI 46544648477](https://github.com/FlareZ123/bb6/actions/runs/46544648477), cb9562f3bb6a46042e0df82c202c69a3bb3d024f: near_step, guard, repeated_guard. Standard Lean axioms only.
- G16PositiveGrouping.lean, [CI 46544305385](https://github.com/FlareZ123/bb6/actions/runs/46544305385), 5990d33f27a91b0d50087eb95121dca8be446d20: authentic safe orbit ordinary digits >=3, carry signals >=2 in the natural encoding, exact grouping of passive additions followed by a carry. Thus the nonnegative grouped domain is justified rather than assumed for these source arithmetic transitions.

## Compressed target search

The ordinary monotone gate chunks partition (B_0,B_0+S]. A widened interval can protrude one integer into the next chunk. To test H, seek its containing chunk and test H>=end-2. Otherwise seek H-1: the only additional case is a preceding phase with p=1 and endpoint H-1. For the first chunk, check the last phase of the previous period when that period exists. The high-power residue test permits such wrap because it considers arbitrarily late periods; a small literal power in the first period does not.

transient-spectrum.cjs uses the same bounded scalar DAG summaries as periodic-spectrum.cjs. It takes at most two logarithmic-height descents per target; the residue criterion remains complete for the enlarged interval union, which itself is only a sufficient exclusion for actual states. Run node transient-spectrum.cjs. Receipt: 406,234 exact wide-membership comparisons, 4,000 period classifications, 49,270 transient-envelope checks, and 2^4096 synthetic active phases excluded by one dyadic query with 8,194 node visits. Both early depth 2 and depth 3 exclusions still pass: [17,19]+8n and [20,22] or [38,41]+32n contain no powers of two.

For the other 66 observed consecutive lifts, Agent27's older periodic reference +/-5 condition is sufficient for the expanded guard too: a reference belongs to the five-state envelope (or the exceptional all-odd endpoint); every possible outgoing state in the expanded interval is within distance at most 5 of any such reference post-state. More directly, all possible phase states are within 5 of the reference after H carries by the pairwise contraction. These claims concern fixed parent drivers, not arbitrary future children.

## Limits

This removes the need to wait through an entire response-period stabilization before checking high powers. It does not show that the guard excludes powers at every future depth, nor does it exclude an authentic hit during the first H carries or during a parent transient. The first 68 fixed-parent robust exclusions remain computationally conditional except the explicit small arithmetic cases. Root-specific all-depth induction is still the unresolved mathematical objective.
