# Exact compressed H041 countdowns

A 15-cycle jump can require an integer 3^n with n itself a 100-digit integer, far beyond explicit memory. [expint.py](expint.py) represents exact integers by finite sparse sums of rational coefficients times 3^E, where E is recursively an integer of the same kind. The [lazy_frontier.py](lazy_frontier.py) runner applies the ordinary exact event evaluator and the certified 15-cycle geometric sums without expanding these powers.

## Arithmetic argument

Addition and multiplication use formal sums and the exact law 3^E*3^F=3^(E+F). Near-equal exponents may be combined by shifting the coefficient by an explicitly evaluated small power. For a sign comparison, order exponents recursively and consider the leading coefficient c, total absolute magnitude S of the lower coefficients, and gap delta to the second exponent. Choose k with S/|c|<2^k. If delta>=k, then the lower terms have magnitude strictly less than |c|*3^E, so the sign is determined. Otherwise combine all terms within distance k of the largest exponent exactly and repeat, reducing the number of terms. No logarithmic or floating-point estimate is used to accept a branch.

For modular evaluation, clear denominators D and evaluate the integral numerator modulo mD; its residue is divisible by D. Evaluate 3^E modulo the coprime part by Euler's theorem, recursing on E modulo phi(m); handle the 3-power factor exactly by divisibility and combine via CRT. Floor division by positive b subtracts the exact residue modulo b and divides the rational coefficients by b. Unsupported explicit materialization or factorization raises rather than guessing. The saved version also uses the exact integer hash (CPython's known prime modulus) rather than the prototype's constant symbolic hash.

These are mathematical arithmetic identities, not an accepted Lean proof. Local checks included 1,000 moderate prototype arithmetic cases and 250 tests of the exact-hash module against materialized Python integers. One event from the compressed 118-digit frontier was evaluated by both versions with identical exact results.

## Reproduce the frontier

First run:
```
python cycle15_general.py --start frontier14038.json --until 160000 --out frontier160000.json
python lazy_frontier.py --start frontier160000.json --steps 2315 --out frontier_lazy.json
```
The latter count is the actual number of macro-dispatch iterations (a jump or one ordinary terminal event). Each dimension is certified by coefficientwise polynomial execution before any jump in that dimension is permitted. No general dimension theorem is assumed. The saved version has an exact-hash implementation and may be slower than the original prototype. The complete replay of this saved runner has not yet been rerun from 160000.

The prototype reached terminal-event index
```
23544711350745555228199238194761032533125924822035066562066913204963384998536235279709134737829881307830303658376108967
```
with odd-three terminal, 59 sparse terms in the exact defined-transition clock. It crossed several terminal tail resets, all of which returned to odd-three, including the stop-three/odd-two pair at indices ending 08796 and 08797 of the same 118-digit prefix. Additional certified cycle dimensions during the compressed trajectory were 11,13,14,19,21,22. These are finite trajectory observations. They neither prove nonhalting nor give a weighted Cover; the local collision shield and tail-pop lemmas are the mathematical basis for the next inductive step.

The stored clock is exact in the paper-level root-map model. It is not a kernel-accepted source clock. This arithmetic engine is general enough to support recursive exponent countdowns if the orbit later creates them.
