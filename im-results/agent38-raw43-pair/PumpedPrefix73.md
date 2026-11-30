# Raw44 leaf 73: pumped-prefix crossing invariant

Exact table: `1RB1RE_1RC0LB_0RD0RA_1LD1LB_---1RF_0RC1RB`.

The certificate cross-73-pump.json.gz.b64 uses the general crossing-history proof in CrossingFrontier.md. Uncompressed SHA256: 9b34c473e8d61c2c67c49b75cbb7cb74a902212a2b04cab6b30b8d72f8a599b3.

Discovery: collect two million exact transitions, grouping new-left-frontier returns modulo three. In phase zero remove the maximal power of P=00111001. There are 38 suffixes observed with at least three powers, and five finite startup words with fewer than three powers. L0 is the union of those five words and P^3 P* times the finite suffix language, followed by arbitrary zero padding. Compute L1 and L2 as exact regular images under the first and second crossing transducers, prepending the newly reached blank each time. Determinize and minimize. No widening was necessary. The phase-three return image is contained in L0. This preserves the finite suffix independently of the unbounded prefix counter.

Independent checker: python check_crossing.py cross-73-pump.json.gz.b64
- entry: 7 steps, B, head -1, word 00111
- phase 0: 403 DFA states, 255 local rows, 6714 local visits, 672 domain product states, 1122 image product states
- phase 1: 425 DFA states, 5 local rows, 5 visits, 425 domain and image product states
- phase 2: 426 DFA states, 23 local rows, 88 visits, 439 domain product states, 441 image product states
All obligations passed. This proves nonhalting for all completions by the general crossing-history return lemma. Source Lean instantiation pending; no global roster decrement claimed.
