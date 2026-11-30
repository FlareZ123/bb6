# G16: five-state windows, conserved flux and binary top gate

## Exact five-state window and single-period trap criterion

For an ordinary incoming carry C(c), define the window minimum transformation

    g(m) = ceil((m+c+2)/2) = floor((m+c+3)/2).

For add(a), g(m)=m+a; for quiet, g(m)=m. Whenever m>=2, the image of the five consecutive integers [m,m+4] under the state transformation is **exactly** [g(m),g(m)+4]. Inclusion follows from the parity identity in the [main dossier](README.md); equality follows because the affine map mod 5 is injective. Thus a whole input word acts on a five-state window by applying the scalar minimum map G, with no state-dependent parity corrections.

If a word W has N>=1 carries, its minimum map is

    G(m) = ceil((m+B0)/D), D=2^N.

Compute B0 starting with B0=0,D=1: for an addition a, increment B0 by Da; for a carry c, increment B0 by D(c+2) and double D. Quiet has no effect. This uses the composition identity for integer ceiling division. In particular G(m)=m iff B0 <= (D-1)m <= B0+D-1. Thus there is one fixed window minimum, except if D-1 divides B0, when there are two adjacent ones (restricting to valid m>=2). Iterating G from any initial valid minimum monotonically approaches a fixed minimum in finite time: G is monotone and the gap after a word is at most the ceiling of half the prior gap, and the sequence cannot remain indefinitely at a nonfixed adjacent integer. Consequently a one-level response to W is eventually confined to at most six boundary states.

**Endpoint pair.** Suppose m and m+1 are fixed minima with m>=2. The two minimum paths remain exactly one apart at every phase, since equal paths can never separate and the gap cannot increase. At a carry phase this implies the lower minimum plus c is even. The state beginning at m therefore follows the lower minima and emits a carry at every incoming carry. The state beginning at m+5 follows the lower minima plus 5 and emits an addition at every incoming carry, never any carry. Both return after W. This proves a permanent silent upper stream if the authentic boundary state equals m+5 and its future incoming word really repeats. Conversely, a fixed all-odd state x>=7 gives two fixed minima x-5 and x-4: absence of carries forces the minima to remain adjacent and the state x follows the upper endpoint. For an all-odd periodic response with period dW, apply the converse to dW; monotone G has no nontrivial cycles, so both minima are already fixed under W, and the upper state returns after W. The bound x>=7 is automatic for periodic all-odd responses containing a carry: for x<=6, odd x+c implies x'=(x+c+7)/2>x; states >=7 cannot decrease below 7 under an odd carry. Thus a periodic all-odd response to a word containing at least one carry is possible precisely when its minimum map has two adjacent valid fixed minima. Its state is the upper endpoint m+5, not an arbitrary member of a residue cycle.

This is stronger than the residue trap test: a nontrivial boundary residue cycle cannot itself be a carry-free periodic trap, and a candidate trap can be located from one scalar recurrence without materializing all residue-cycle words. It is conditional on the authentic input and initial state; no such state was found on the root. FiveWindow.lean formalizes window inclusion, minimum-gap contraction, both endpoint directions and signal mass. Its first CI run 46327602304 was queued at writing.

## Conserved flux

Set mass(quiet)=0, mass(A(a))=a, mass(C(c))=c+4. An ordinary level preserves

    x' + mass(output) = x + mass(input).

The identity follows in both parity branches without approximation. Sum over a finite word and over any fixed prefix of levels. For a periodic input/output response, the state difference vanishes, so the outgoing mass equals the incoming mass per period. The rightmost base stream contributes mass 8 per macro transition. Therefore every periodic carry stream below the dynamic top has total mass 8L over its duration L (unless it has already passed a permanently carry-free level and been normalized to the quiet stream). The native search checks this equality for each newly materialized periodic anchor; mismatch is an error, not a trap.

## Binary positional collapse of the top-event gate

For stack s=[a0,...,a_(m-1)] (m>=2, all nontop entries >=2), define

    V(s) = 6 + sum(i=0..m-1, 2^i a_i).

Then

    topP(s) = Some P  iff  V(s) = (P+2) * 2^(m-1).

The entire nested sequence of carry parity tests is equivalent to divisibility by 2^(m-1), with the implied P nonnegative, and a halting hit is equivalent to V(s) being a power of two, provided the top is positive.

Proof: for a nonempty remaining list xs and current r, use the more general equality r+2*weighted(xs)+4=(P+2)*2^len(xs). In the singleton case this forces even r and gives P=a+r/2. For a non-singleton list a::ys, parity forces even r, and dividing by 2 gives exactly the same equality for ys with r'=a+r/2-2, which is nonnegative by a>=2. Induction proves both implications. Substitute r=a0+2. For the power-of-two converse, V(s)>2^(m-1) from the digit lower bounds, so the exponent is at least m and we choose P=V(s)/2^(m-1)-2. This gives a one-integer target for global invariant search. WeightedGate.lean states the main equivalence and forward power gate; its first CI was dispatched at writing.

## New native finite prefix

[Successful CI run 46327597288](https://github.com/FlareZ123/bb6/actions/runs/46327597288), [committed trace](native-run-46327597288.json). The checked signed 128-bit native search with fused ordinary-level lifting and direct sparse replay matches all 42 preceding JS events (t, P, odd, m), then produces four new events. **46 top events without hit through 511633550085092486608285145526 macro transitions.** Event 46 is t=89360771168246025432147353783, P=156989931467884466903898958895. Finite cutoff: 500M direct anchor carries and 435188479 lifting iterations; last materialized anchor depth 70, period 3689348814741910323200000000, 3605465 carries. All new anchors passed the exact conserved-flux gate. This is computational evidence, not a kernel-certified finite prefix or an all-time result. A larger-budget native run has been dispatched. Local runtime was unavailable, so Lean source checks and native compilation use CI. Corrected CarryStream compiled in run 46325736168, which failed subsequently in ModFive (retry 46326956329 queued at writing).

No change to the global residual count. The G16 16-table external equivalence is not yet transported to the local source Covers.
