# F368: state-dependent long excursions and causal inner trajectories

## Exact reduction

Use the notation of [F368-bounded-pending.md](F368-bounded-pending.md). Let S be the 457 normalized clean-boundary suffixes. At each such boundary the first pending grammar return has shape U^a m w, with a in {1,2,3}, m in {B,b}. Write D^j(w) for the partial iteration of the full-word clean grammar, retaining its regular prefix. The marker equations, valid for an arbitrary unread right tape, are

* P(Bw) = UB D(w), P(bw) = Ub D(w);
* D(Bw) = V E(w), D(bw) = Cw.

Consequently, for any positive valuation k = v_X(P), not merely k <= 302, the k pending returns succeed exactly when the first pending return and the first k-1 enclosed D returns succeed. Their final suffix is m D^(k-1)(w). The next clean return is V E(D^(k-1)(w)) for B, and C D^(k-1)(w) for b. The proof is induction on pending returns using the fixed marker, plus the fact that each successful subsequent pending return emits exactly U, and so reduces the X valuation by one. This separates inner failure, clean-exit failure, and exit from the chosen roster. The source-level marker lemmas and causal lifting are in F368InnerExcursion.lean (source submitted, kernel acceptance pending).

## Exact finite refinement

The independent compressed grammar experiment enumerated every s in S, every valuation k from 303 through 512, and all preceding inner returns. Of 95,970 pairs, 94,305 clean exits are again in S, 13 clean returns halt, and 1,652 clean exits leave S. There are no pending-return failures in this range. At k=303 specifically, 455 pairs stay in S, one halts on the clean exit, and one exits S. All 1,652 exits arise from the eight b-marker first-pending seeds. The B-marker seeds either stay in S or have a clean-return hazard.

The 13 exact hazard pairs (zero-based row number in lexicographically sorted S, valuation) are:
```
(41,307) (75,382) (83,307) (142,406) (209,455)
(217,307) (218,307) (256,307) (260,303) (274,388)
(298,307) (343,350) (390,344)
```
The rows with any exit from S are 33 and 450–456.

Thus a strictly weaker sufficient condition than global cap302 is: at every genuine successful clean boundary, the valuation and suffix select an inside edge of this extended graph (including all old capped edges). By induction all clean blocks succeed and remain in S. The condition still needs an all-time authentic-orbit proof; an exit from S is not a halt. This is a finite experiment, not a kernel certificate for the extended graph.

Reproduce using `python f368_excursion_refine.py`. The committed checker reuses the existing grammar evaluator; the equivalent independent implementation was actually executed locally.

## Causal merger

Let R_0 be the empty full word and R_(j+1)=D(R_j), the authentic normalized-section orbit before splitting off its regular prefix. Suppose an inner seed w satisfies D^a(w)=R_b, and the enclosing excursion starts at genuine section n with b <= n+a. If the first a enclosed returns are certified, no first authentic halt can occur in a subsequent enclosed return: enclosed step j>=a invokes the root edge with index b+j-a <= n+j, strictly earlier than the enclosing pending edge n+1+j. Arbitrary-right-tail source lifting makes this an actual return, not an inference from statistical similarity. This argument holds for arbitrary valuation k; it does not ensure that the following B-marker clean exit E succeeds or that the next suffix belongs to S.

Searching 2,048 authentic full-word sections and up to 128 inner iterations per seed yielded 35 exact causal mergers (34 already equal to a root word; one after seven enclosed iterations), all with b<=39. The cap302 graph's shortest section distance d(s) satisfies b<=d(s)+a for every merger. At any genuine boundary n<304, all previous complete excursions must have been capped, since a valuation >=303 takes >=304 sections to complete. For n>=304, b<=39 suffices directly. Hence the causal inequality holds at every genuine occurrence of these 35 roster states, even if earlier completed excursions had larger valuations.

The checker computes the full-word matches and Dijkstra distances directly. The finite merger matches still need source certificates before being used in a final Lean theorem. The unmerged 422 states and the clean exits remain genuine obstacles. In particular, this is neither a verdict for F368 nor a BB(6) upper bound.

## Next steps

Certify the exact finite merger table with the existing packed grammar, then seek an inductive restriction on genuine visits to the remaining high-valuation states or a closed description of their inner words. Do not infer avoidance from the previously executed finite blank-orbit scans. 
