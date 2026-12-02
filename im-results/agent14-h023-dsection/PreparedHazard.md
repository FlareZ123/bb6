# Prepared Good-root halts: obstruction to universal root-family closure

**Status (2 December 2026): exact finite literal-table computation, not a blank-start machine decision.** The broad root family `Good` from Double.lean is not a valid nonhalting invariant. The original source-checked positive returns in H023.lean and Double.lean remain valid. What fails is the proposed missing universal return for the even-transfer branch.

Use the reflected configuration conventions of H023.lean, with nearest-first rays, `U(p,m)=(10)^p1^m` and `root(w)=D(blank,0,w)`. The prepared root

`root(00 U(12,5))`

belongs to Good (extra-zero branch, m odd). It reaches the E configuration `E(0^4(01)^16,1^6)` after exactly 148 successful transitions and fails at the sole B1 query after **1,338 queries from the prepared root** (1,337 successful primitive moves). The E configuration alone fails after 1,190 queries. Thus the remaining Good-closure obligation is actually false, not merely difficult.

The transfer clock is the existing root-zero (7), root-consume (16), and internal-even-reduce with p=3,i=6,m+1=5: 2*3+2+14*6+3*5+18=125. Sum 148. Independently the literal-table replay reconstructs that exact E configuration.

More exact prepared counterexamples (z even and k even >=4) follow. Their prepared Good roots are 00 U(k-4,z+1). Every row was checked in a direct primitive simulation derived from the exact literal table, including the E bridge and the last live B1 state. No row is claimed reachable from blank.

| z | k | E halt query | Good root halt query |
|---:|---:|---:|---:|
| 4 | 16 | 1190 | 1338 |
| 34 | 50 | 12842 | 13318 |
| 42 | 46 | 12388 | 12860 |
| 50 | 42 | 12030 | 12498 |
| 58 | 38 | 11768 | 12232 |
| 66 | 34 | 11602 | 12062 |
| 80 | 72 | 41602 | 42370 |
| 88 | 68 | 41220 | 41984 |
| 98 | 14 | 19072 | 19488 |
| 106 | 10 | 18906 | 19318 |

Reproduce with `node prepared_hazard.js` (standard Node only). The script derives reflected transitions by parsing the original H023 literal; it does not depend on the accelerated simulator. Independently executed BigInt literal-table checks in this invocation returned the times above. The source-shaped Lean draft PreparedHazard.lean uses the existing checked D-section semantic bridge and a 432-query macro evaluation, with no proposed axioms or native oracle. **The new Lean file is not compiled:** local container command failed ClientError and Python failed ServiceUnavailableError before execution. Do not mark the new theorem kernel-accepted until this source and its imports compile and the axiom profiles are checked.

## Consequence for the research programme

It is insufficient to establish closure for all U and 00 U with odd tail: the latter contains actual halting prepared inputs. A successful invariant must be seed-sensitive and exclude these inputs, or an exact accelerated root iteration must hit a halting branch from blank. In particular do not continue trying to prove the false universal E(z,k) safe-return claim. The five-point diagonal z+2k=134 is an observed finite pattern, not an all-integer theorem. The authentic initial root is U(1,1) at primitive step 3. No new blank-start decision, global Cover, or BB(6) bound is asserted.
