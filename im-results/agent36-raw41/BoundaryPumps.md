# Two-sweep boundary pumping certificates

Thirteen remaining leaves of Raw41 five-hole children 049, 054, 055 and 116 have exact affine return certificates. Each theorem `never` applies to every completion of its specific partial table. Each `growth` theorem has a positive step cost and increases the shared periodic exponent by one. This is a mathematical nonhalting proof, not a finite simulation result.

| Child | Leaf | Entry | Return cost |
|---|---:|---:|---:|
| 49 | 147 | 1 | 20n+37 |
| 49 | 148 | 1 | 12n+20 |
| 49 | 192 | 1 | 24n+39 |
| 54 | 0 | 17 | 28n+60 |
| 54 | 63 | 10 | 8n+29 |
| 55 | 5 | 13 | 28n+28 |
| 55 | 6 | 12 | 24n+36 |
| 116 | 148 | 1 | 16n+23 |
| 116 | 149 | 1 | 8n+15 |
| 116 | 150 | 10 | 18n+33 |
| 116 | 151 | 10 | 16n+29 |
| 116 | 162 | 1 | 16n+21 |
| 116 | 178 | 11 | 16n+29 |

All 13 growth and 13 nonhalting theorems compiled with Lean 4.36.0-rc2 using the original Agent46AutoPump source (blob 9fb5e24599f4037123dc87d4e722f400eccabf6b), with the accepted Canonical77 dependency artifact 14997966221 (run 45554648116, SHA256 b55e4c939da70aaa4d2f50f5721b9183ab776682f1b682f647ee27aa6cc5da17). All theorem axioms are [propext, Quot.sound]. Source files: Raw41New{049,054,055,116}BoundaryPumps.lean. JSON fixtures: certificates/boundary-pumps-{049,054,055,116}.json.

The previous exact first-hole enumeration and FAR search (run 46080134973) give 235/232, 65/63, 106/104, 224/218 total/FAR-covered open leaves, respectively. The new certificates account for the 3, 2, 2, 6 residuals. The proposed weighted bounds are 370, 85, 83, 121. Full child Cover assembly completed: source runs 46210066636 (049), 46210070619 (054), 46210073770 (055), 46210076953 (116). Lean compiled all 24 branches and each final `Raw41NewNNN_bound` with [propext, Classical.choice, Quot.sound] in runs 46210188107, 46210191645, 46210195059, 46210198487 respectively. The job conclusions are failure solely because the final grep searched for a literal escaped shell variable rather than the expanded module name. That assertion is corrected. Child 116 was already part of the accepted prior 16-cylinder graft (run 46083968178); its new affine certificate set is an alternative, not a new coverage decrement. Children 049, 054, 055 add three distinct new full child bound theorems to the prior 16. No global Canonical38 decrement follows from these local proofs.
