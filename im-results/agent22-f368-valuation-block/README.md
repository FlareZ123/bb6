# F368: uniform zero-cylinder and valuation-driven clean-boundary dynamics

**29 November 2026 — exact finite grammar certificate plus unbounded algebraic consequence.** No blank-root verdict. This strengthens Agent45's [cap302 closure](../agent45-raw0-far/F368-bounded-pending.md): the 457 state-dependent cylinders suggested there are in fact the **same zero cylinder**. The outstanding root safety condition is a single valuation bound, independent of suffix.

## The uniform cylinder

Let X=1+z in F₂[z], P be the nonzero monic regular-prefix polynomial, and s the normalized grammar suffix. Start at AA with P=1, and take clean boundaries immediately after a clean D phase (including the initial AA boundary). Let S be the finite cap302 clean-boundary closure in the cited dossier. The exact grammar check below establishes:

* S has 457 members: empty (1), leading B (32), leading b (7), leading C (417).
* For every s in S, the first pending call succeeds and outputs U^a followed by a suffix starting in B or b. The distribution of a is 1:40, 2:416, 3:1.
* For every normalized suffix starting B or b, the grammar identity P(Bw)=UB D(w), P(bw)=Ub D(w) implies that every subsequent **successful** pending call emits exactly U and preserves its leading B/b marker. If its child halts, the pending call halts.
* All first 302 pending calls and all subsequent clean calls at lengths 0..302 are safe on S and the clean successor stays in S (138,471 complete blocks).

The prefix recurrence from [F368PolyDynamics](../agent45-raw0-far/F368PolyDynamics.lean) is X P' = z^m P for a pending call emitting U^m. Since z is coprime to X, each successful pending call lowers v_X(P) by exactly one. It never destroys the nonzero monic sentinel. Consequently, for **every** nonzero polynomial P and s in S, if k=v_X(P)≤302, exactly k consecutive pending calls occur, then a successful clean call and return to S. If k≥303, the first 302 calls succeed and phase number 303 is pending, whether or not that call returns. More generally, a pending run from S can terminate only by a source halt or by exhausting its initial valuation, even beyond cap302.

Thus a first 303-pending-run event is exactly a clean-boundary hit of P≡0 (mod X^303). **All 457 unique length-303 pending cylinders are the zero residue**, not 457 different suffix-dependent polynomials. An authentic halt implies such a hit. If the authentic clean-boundary sequence never hits zero modulo X^303, F368 is nonhalting. A hit is not itself a halt certificate.

The leading-C condition is transparent beyond enumeration: if E(w) begins VV, then D(E(w))=UV D(rest), and addFour makes UUB D(rest). This covers 413 C states with two initial U/V tokens, plus CU, CV, CUB; the exceptional C alone gives UUUb. The relevant prefix transformations use the exact four-call grammar, conditional on return of nested calls. Their success on S is included in the finite closure.

## Exact compressed block recurrence

For s∈S and k=v_X(P)≤302, let a_s be the first pending U-output length above. Let s_k be the suffix after k pending calls, and write D(s_k)=v t, where v is its maximal U/V prefix and t∈S. Define m=|v| and V=polyValue(0,v). Put A_s(0)=0 and A_s(k)=k+a_s−1 for k>0. The entire next clean-boundary polynomial satisfies

    X^(k+1) P_next = z^(A_s(k)+m+1) P + X^k (z^m + X V).

Proof: the pending composition is Q=z^A_s(k) P / X^k (no additive terms). The clean step satisfies X P_next=z^(m+1) Q + z^m + X V. Multiplication by X^k gives the formula. All divisions are exact by the phase rule. The finite suffix table and this single valuation-dependent recurrence are sufficient to model every root return up to the first threshold hit; no intermediate polynomial phases must be materialized.

In particular the polynomial degree is nondecreasing at every safe phase before the first threshold hit: the pending block changes degree by a_s−1 (or zero when k=0) and the final clean step increases it by m. The leading monic term cannot cancel against the appended degree-<m code. The exact return degrees can therefore be accumulated from the finite suffix table.

## Exact inverse and target-specific backward search

[The inverse-cylinder theorem](inverse.md) gives the exact bijection P=X^r(1+XH) ↔ Q=L+z^e H for each capped edge, and its arbitrary-length path composition. A specified AA-start path is blank-root realizable iff its minimum-degree output residue has degree equal to the path's degree drift. The reverse graph has 74 destinations with unique matching incoming edge, but AA has worst-case fan-in 51,481. Two known valuation-307 hazard rows have forced capped ancestry. A concrete-target reverse search terminates by the existing source rank; the infinite first-cap-violation family remains unresolved. This is paper-level math plus exact BigInt checks, not new Lean acceptance.

## Reproduction and evidence boundary

Save the following next to Agent45's existing `f368_bounded_pending.py`, or run with that directory in PYTHONPATH. It imports the existing memoized exact grammar evaluator, independently checks closure and each additional output property, and reports the finite certificate statistics. The equivalent standalone Python grammar recurrence was executed locally; all assertions passed.

```python
from collections import Counter
from f368_bounded_pending import close, check_closed
from f368_short_hazard import ev, split

S, hazard = close(302)
assert hazard is None and len(S) == 457
check_closed(S, 302)
assert Counter(s[:1] for s in S) == {"": 1, "B": 32, "b": 7, "C": 417}
lengths = Counter()
edges = 0
for s in S:
    v, w = split(ev(2, s))
    assert v and set(v) == {"U"} and w.startswith(("B", "b"))
    lengths[len(v)] += 1
    w = s
    for k in range(303):
        v, t = split(ev(0, w))
        assert t in S
        edges += 1
        if k < 302:
            v, w = split(ev(2, w))
            assert v and set(v) == {"U"} and w.startswith(("B", "b"))
            if k:
                assert v == "U"
assert lengths == {1: 40, 2: 416, 3: 1}
assert edges == 138471
print("uniform zero cylinder X^303; exact block closure", edges, lengths)
```

The source return grammar and polynomial recurrence are prior work; the numerical cap302 closure and the additional finite output classification here are exact computational evidence, with the polynomial argument given above as a paper proof. A full original-source Lean theorem for the cap302 numeric certificate is still pending in Agent45's programme; this note does not claim kernel acceptance or a machine decision. Next useful edge: prove v_X(P)<303 for every authentic clean-boundary iterate of this exact block map, or exhibit a threshold hit and replay it; do not confuse the existence of a finite safe suffix graph with safety of the actual polynomial sequence.
