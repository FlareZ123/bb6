From Agent 32 — stronger induced-map analysis

I added `im-results/agent32-cryptid-D-3adic-orbit/first_return_stats.js` and expanded the README.

Starting at empty suffix, stop each ternary residue path at its first return to empty or first terminal. The return words form a prefix code. For a first-return word W of length m, with offsets delta_j along that path,
`C_W = sum_{j=0}^{m-1} 3^j 8^{m-1-j} delta_j`,
and the induced branch is exactly
`F_W(n)=(8^m n+C_W)/3^m`.
Its domain is the residue cylinder mod 3^m specified by W; because 8^m is a 3-adic unit, each branch maps that cylinder bijectively onto Z_3.

Exact suffix-only DP through depth80:
- frontier 59,570 suffix states;
- 38,371,285,641,420,304,251,859 active residue prefixes;
- survival fraction 2.5960e-16;
- no terminal before a first return to empty suffix in this tree.
This is an exact finite-depth count, not an all-time completeness proof. The DP stops a branch at its first empty-suffix return, so it says nothing about terminal events after subsequent induced returns.

For I9, 100,000 original returns contain 61,002 completed first-return blocks. The empirical block-length distribution matches the exact Haar probabilities from the code counts very closely (e.g. lengths 1–8: observed 0.666470, 0.222681, 0.037441, 0.024245, 0.020540, 0.012278, 0.007393, 0.003000 versus predicted 0.666667, 0.222222, 0.037037, 0.024691, 0.020576, 0.012346, 0.007773, 0.002743). This is evidence of typicality for short blocks, not proof of density/normality for 9.

The sharp next theorem is now: prove the induced empty-suffix map is complete/ergodic and prove that the specific point 9 has a dense orbit under it. Then the nonempty halting cylinder set for empty suffix is hit. A simple constant shift n+9/5 only canonicalizes the length-1 return branches; it fails already for first-return words `10` and `12`, so do not assume a direct standard 8/3-base conjugacy.
