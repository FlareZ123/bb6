# Raw45 B1=0RE, E1=1RD: complete five-hole Cover candidate

The literal parent is `1RB---_1RC0RE_0RD---_1LD1RB_---1RD_------`. Blank execution first queries B1 at primitive time 6 and E1 at time 7. The intended weighted Cover bound is 10000, applied to all 25^5 literal completions. This is a local Raw45 subtree, not a Canonical37 decrement.

## Four previously ungrafted counter leaves

Each residual is `1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LAx`, with x in {0RF, 1LC, 1RB, 1RE}. The only undefined row is C1. A deterministic first-hole scan (100-step translated cycles, width 1–8 sparse n-grams, then 1000 and 9994-step scans) identifies exactly these four unresolved leaves in this parent; the other leaves are 4,851 translated cycles, 829 last-hole queries, and 113 n-grams, with 252 splits and maximum queried time 170. The literal scan uses all 24 nonhalting transitions and treats a missing-row halt separately.

The common source recurrence is implemented in [Raw45D2RE1RDCounter.lean](Raw45D2RE1RDCounter.lean). In the source zipper, let Z=00, I=10, P=01 (the latter reversed for the left stack). The E-phase A(n,R) scans the next bit, with n carried ones and a fixed low frame. The E1/D0/D1/B1 packet advances across a one in 4 primitive transitions; E0 writes one, and the repeated F0/A1 packet clears each consumed bit in 2 transitions. The F1 variant restores the fixed frame.

| F1 | Fixed low bits | Left marker | Turn cost | Genuine E-phase entry |
| --- | ---: | --- | ---: | ---: |
| 0RF | 2 | 1 | 13 | 29 |
| 1LC | 2 | 10 | 13 | 29 |
| 1RB | 2 | 1 | 11 | 27 |
| 1RE | 0 | 1 | 1 | 17 |

With shift s and turn cost c, the exact arbitrary-tail reset is A(n,Z R) → A(0,Z^n I R) in r(n)=1+2(n+s)+c transitions. The same reset on blank produces A(0,Z^n 1), preserving the finite high sentinel without adding an artificial explicit trailing zero. A(n,I R) → A(n+1,R) costs 4. By the shared binary traversal lemma, A(0,Z^n R) → A(n,R) costs T(n), where T(0)=0 and T(n+1)=2T(n)+r(n)+4. The terminal singleton 1 advances into blank in 4 more moves and resets to a larger power-of-two phase. Thus the authentic blank run admits positive-cost epochs of length T(n+i)+4+r(n+i+1), with initial offset i=2 only for F1=1RE, and i=0 otherwise. No epoch reads C1.

**Accepted:** [Original-source RC2/axiom gate 46261236721](https://github.com/FlareZ123/bb6/actions/runs/46261236721) concluded success at 12:20:14 UTC on source `37913acd864758840405a15a2a61b7f4ff5885cd`; artifact [15309754622](https://github.com/FlareZ123/bb6/actions/runs/46261236721/artifacts/15309754622), digest `sha256:c0015a5269287fdd2701849ecccdce632b1568d18c306c097fa005006eb31b59`. The entire literal five-hole weighted Cover at 10000 is source-accepted. Lean 4.36.0-rc2 also checked the exact entry and universal growth lemmas locally against the extracted matching Z0/step0/run0/sweepL and counter definitions, with only propext and Quot.sound. The original-source nonhalting bridge was represented by its interface locally; the exact repository closure and full parent Cover subsequently passed the source gate. The four grafts are literal-table checked, not accepted on scan evidence alone.

## Full parent integration

Run `python im-results/agent24-raw45/generate_depth2_re.py re1rd im-results/agent24-raw45/generated`. The generator reuses the established exact ZipThreeHoleAudit and Hybrid kernel-checkers, emitting all 24 third-hole children and the root `Raw45D2AutoRE1RD.cover`. Generation and source/axiom checks have passed at the pinned revision above. No global roster decrement follows from this local Cover.
