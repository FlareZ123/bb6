# Raw34 D1=1RD, C1=1LB: six-hole Cover assembly

Parent: `1RB---_1RC---_0RD1LB_1LC1RD_------_------`, codes [21,0,22,0,11,15,16,23,0,0,0,0]. Target: `Cover (WeightedBound 2000) parent`. The 25 B1 children partition 25^6 = 244,140,625 physical completions. **Status: six representative children accepted in original-source CI; the last two have locally checked recurrence candidates and are being composed. The parent theorem is not yet source-accepted.**

## Exact partition and acceptance

| B1 representative | Bound | Source status |
|---|---:|---|
| 2 (0LA) | 431 | [success 46261066674](https://github.com/FlareZ123/bb6/actions/runs/46261066674) |
| 6 (0LE) | 2000 | two residual recurrence proofs added; parent batch pending |
| 8 (0RA) | 431 | [success 46261059212](https://github.com/FlareZ123/bb6/actions/runs/46261059212) |
| 12 (0RE) | 431 | [success 46261063267](https://github.com/FlareZ123/bb6/actions/runs/46261063267) |
| 14 (1LA) | 431 | [success 46261744962](https://github.com/FlareZ123/bb6/actions/runs/46261744962) |
| 18 (1LE) | 2000 | last known growth row resolved locally; parent batch pending |
| 20 (1RA) | 278 | [success 46234126441](https://github.com/FlareZ123/bb6/actions/runs/46234126441) |
| 24 (1RE) | 431 | [success 46261070322](https://github.com/FlareZ123/bb6/actions/runs/46261070322) |

B1=HALT halts at entry 10. Codes {3,4,5,9,10,11,15,16,17,21,22,23} have closed-control certificates at entry 1, states [1,2,3]. E/F conjugacy handles (6,7),(12,13),(18,19),(24,25). Bound 2000 is necessary for the present assembly because late-query refinements encounter finite halting completions at 631, 556 and 1852 transitions; all smaller bounds are lifted.

## Exact new recurrences (29 November)

* `Agent23C1LBCode6Defects.lean`: [21,0,22,6,11,15,16,23,2,19,23,19] reaches a left boundary gate at step 25 with six marks. Exact unary-defect transport/drain yields the all-time map n → 2n+2.
* Same file: [21,0,22,6,11,15,16,23,14,7,25,11] reaches state D scanning the right blank at step 33. Left word, nearest first, is 0 1^(2k+1) 0 1^b, starting (k,b)=(1,4). Set m=b+3k; the next section has (floor(m/2),3 if m odd else 4). The exact induction covers arbitrary parameters with the stated invariant, not just sampled traces.
* `Agent23C1LBCode18Growth.lean`: [21,3,22,18,11,15,16,23,7,8,0,14] reaches the D right-blank family at step 920, left word 0 1^5 0 1 0 1^(3n+7) 0 1 0 1^3 0 (1^4 0)^n 1^5 0 1. Four framed phases take 18n+100, 18n+104, 18n+112, 18n+146 steps, respectively. Their composition gives exactly 72n+462 steps to family(n+1), from family(0), forever.

The three proofs were individually kernel checked in Lean 4.36.0-rc2 against copied zipper primitives; original-source adapters use `never_of_growth`. Exact matching in `Agent23C1LBExtra.lean` and generator was wired in commits e876c1c452b11f3f01f48bdfe8ce947a2e8664f3 and 72902be47d85024a447c70d325a1ea1dd067dcbc. These are genuine unbounded recurrences, not bounded-run extrapolations. Original-source acceptance still depends on CI.

Earlier proofs: Nested/NestedA (three base machines and conjugates), Binary/Binary2 (six base variants), Defect/LeftDefect (unary doubling/quadrupling). The 175-entry symbolic witness bank has decompressed SHA256 a8e7db47d7aa2d094ac95c0c6b7f9a398336747adc24939b9b87fd44381434a4. Sweep tuple order [side,lp,rp,I,O,L,R,k]. Every witness must pass its actual Lean checker.

## Composition and remaining obligation

[Parent batch 46270120757](https://github.com/FlareZ123/bb6/actions/runs/46270120757) reuses the accepted child artifacts, regenerates codes 6 (cap100) and 18 (cap300), merges generated imports, checks `BB6.Agent23Raw34D1RDC1LB.cover` and `BB6.Agent23Raw34D1RDLive9.cover_from_live9` against original source, and audits axioms. The old code6 diagnostic 46263213227 had two residual capped leaves; exact identities will be established by regeneration, not inferred solely from their count. The obsolete queued code18 job 46263217960 was canceled to conserve shared runner capacity. The current batch preserves unresolved rows on failure. The manifest claims the unconditional C1LB Cover, not a full D1 parent.

If accepted, this reduces the independent live C1 branches of D1=1RD from ten to nine (2,6,8,12,14,18,20,21,24); C1=0RB was accepted in [46232732657](https://github.com/FlareZ123/bb6/actions/runs/46232732657). Even both six-hole Covers do not close D1=1RD, Raw34, or Canonical37. No global BB(6) solution or global quotient decrement is claimed.

## Reproducibility and historical diagnostics

`generate-c1lb-b1child.mjs` uses the deterministic first-query builder in `select-whole-slices.mjs`, FAR depths 4–6, exact translated sidecycles, symbolic pumping and nested theorems. It refuses to emit a full Cover if any leaf remains. The initial sidecycle boundary bug (run 46242946139, diagnostic branch agent23-c1lb-b1-8-recovered-46243690752) was fixed by dbfc734; the accepted child runs supersede the old failing attempts. Cross-agent comparison: Agent40 F/E entry sidecycle and growth banks are disjoint from D1=1RD; Agent50 depth-three matches here were already direct closed-control cases.

Acceptance requires the original-source kernel compilation and standard axiom audit, not merely an artifact or local recurrence check. Keep intermediate progress here until the parent acceptance receipt exists.
