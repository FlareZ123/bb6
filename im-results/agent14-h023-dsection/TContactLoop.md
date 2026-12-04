# A first-contact nonhalting certificate for T gates

[TContactLoop.lean](TContactLoop.lean) gives a sufficient all-time nonhalting certificate for a family of prepared original-table H023 E configurations, conditional on one protected historical first contact. The theorem uses the exact primitive semantics rather than merely the arithmetic atlas.

## Source-level theorem

Use the notation of [FrontierLocality](FrontierLocality.lean). A gate with physical zero buffer z=b+5, alternating-tail length K=k+1, and first-contact depth d=b+2 is gate(b,k). Suppose the protected S prefix ends immediately before a leftward first contact at depth d, and its original successful step reaches D(blank,0,fourRoot(P+1,2i,b+6)). The T word is (10)^(P+1) 11110 U(2i,b+6).

The same prefix, with its untouched left suffix replaced by 1(01)^k, reaches D((01)^k,1,fourRoot(P+1,2i,b+6)) after 4+t+1 moves. This is proved for every k from SafePath.run_patch and a primitive first-contact lemma, not by inspecting sampled traces.

The alternating suffix transfers into the four-one root, then four_to_two and internal_even_reduce produce

    gate(b,k) -> gate(b,k+P+4+2i).

Every segment has an exact positive primitive count. Since the buffer remains unchanged and the increment is strictly positive, the same certificate applies indefinitely. The general theorem live_of_family proves all-time nonhalting from any positive-time family closure, even when the time depends on k. T_self_contact_live instantiates it.

In the physical parameters used in the arithmetic grammar, a T label at depth d with even q and terminal length m=d+4 is a self-contact. Every valid gate requesting d is then nonhalting. This requires the actual protected prefix; a computed T-like label without source provenance is not enough.

## Chronological restriction

When an admissible T label is born at the frontier f, its T->I move extends the frontier only to f+2. Its next large gate, if q is even, requests d'=m-4 independently of the leading alternating parameter. At a previously traversed T label, if the gate did not trigger a future-buffer certificate, then d'<=f+2. Both eligible depths are 3 modulo 4, so d'<=f. Therefore any chain of historical T redirections either exits T, strictly descends in steps of at least four, or reaches a self-contact (which is a nonhalting witness). The arithmetic bound T_strict_chain_bound proves at most floor((d-3)/4) strict redirections from depth d.

At a newly born T root this is a useful sufficient test before entering the next gate: d'=f is a T self-contact, and d'>f+2 gives the existing future-buffer criterion. No claim is made that either case occurs on the authentic trajectory.

## Evidence boundary

The Lean file compiled locally with Lean 4.36.0-rc2 against the verbatim relevant declarations of H023.lean, Double.lean, FrontierLocality.lean, FirstContactTransfer.lean and AdmissibleFrontier.lean (dependency slices, not a full repository CI build). All seven printed theorem dependencies are standard propext, Quot.sound and Classical.choice. No sorry or unproved axioms. The authentic path and reachability hypotheses remain open. No machine verdict, global Cover or BB6 bound change follows yet.
