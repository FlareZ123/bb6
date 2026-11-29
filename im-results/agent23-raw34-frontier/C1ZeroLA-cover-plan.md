# Raw34 D1=1RD, C1=0LA: complete six-hole candidate Cover

The parent is `[21,0,22,0,11,2,16,23,0,0,0,0]` (25^6 physical completions). The cap-300 candidate partition for A1 representatives 3,6,12,14,15,18,24 consists of 2776 capped leaves: 2334 FAR4, 209 FAR5, 212 symbolic pump witnesses, 5 FAR6, 9 late last-hole splits and 7 manual growth rows. All seven manual rows now have arbitrary-length Lean return proofs in a copied exact zipper/table model. The candidate has no uncategorized leaf; original-source preparation and whole-parent checking are still required. No whole-parent Cover or global BB(6) decrement is claimed.

## Manual all-time candidates

| Row(s) | Exact recurrence and blank entry | Source |
| --- | --- | --- |
| [21,18,22,20,11,2,16,23,0,7,14,16 or 5] | moving defect in alternating blocks, entry 15/17 | [Defect](Agent23C1ZeroLADefect.lean) |
| [21,18,22,9,11,2,16,23,19,4,14,0] | A with empty left tape and right 1^(3(n+1))0010; entry 17; triple-block drain with cost T(k+1)=2T(k)+3k+15 | [Binary](Agent23C1ZeroLABinary.lean) |
| [21,18,22,9,11,2,16,23,14,7,0,15] | A with empty left tape and right 1^(2(n+2))0010; entry 42; pair-block drain with one right guard digit, P(k+1)=2P(k)+2k+20 | [Binary](Agent23C1ZeroLABinary.lean) |
| [21,14,22,24,11,2,16,23,0,13,17,25] and [21,14,22,25,11,2,16,23,17,24,0,12] | A with empty left tape, right 1^m0111, m>=3; exact return m -> 2m+1; entry 36; two-row conjugate proof | [Unary](Agent23C1ZeroLAUnary.lean) |
| [21,18,22,13,11,2,16,23,17,14,0,8] | A, empty L, R=111101110 (1111101110)^(n+1); entry 213, exactly 2354+532n moves to n+5 | [Periodic](Agent23C1ZeroLAPeriodic.lean) |

The periodic proof splits the return into seven 66-step rightward and seven 10-step leftward framed block transfers, each proved for arbitrary untouched tails by reduction, plus 2354 literal transition steps. The final tape cut rotates a two-bit word and gives five extra blocks. Lean 4.36 rc2 locally checks `first` (propext) and `growth` (propext, Quot.sound) against the copied exact model. The checked-in source imports the repository definitions and adds the positive-cost original-source bridge; no acceptance until CI succeeds.

For the binary proofs, the arbitrary-tail drain induction exhausts a low block of zero digits, sets the next digit, exhausts the reset low block again and pops the set digit. The pair machine retains a right guard digit, permitting the same induction without invoking its irregular zero-length turn. For the unary pair, a sweep reduces the right run by one while extending the left run by two, ending at the literal two-one marker. The entry and growth declarations of the new Binary/Unary files were locally checked using Lean 4.36.0-rc2 with copied table, move0, run0, join0 and sweepR definitions/theorems: first uses only propext, growth only propext and Quot.sound. The checked-in source versions import the original SweepPumping and Raw34Plan and supply NeverHalts through never_of_growth; this bridge and whole split-plan closure need original-source acceptance. The local Git checkout was unavailable because github.com DNS resolution failed.

## Complete-parent requirements

The pump bank [c1zerola-pump-bank.json.gz.b64](c1zerola-pump-bank.json.gz.b64) decompresses to SHA256 237045e2c46211b1243a65d86e90ed5693ee8f995dc414f105a314d0c7aec1bc. The seven representative nodes/caps/known bounds are 17476/56/259, 36901/312/271, 13376/117/247, 18776/1048/279, 21326/48/91, 52726/805/192, 17426/390/90. Late queries are F0 at 303/416/380/344 under A1=14 B1=24 and their E/F conjugates, plus F0 at 595 for [21,18,22,13,11,2,16,23,5,14,0,20]. Candidate weighted bound 610. Reproduce using `generate-c1zerola-a1child.mjs`, `Raw34D1RDC1ZeroLA.lean`, and manual workflow `agent23-raw34-c1rb.yml` target `zeroLA`. The exact root splits A1 into seven representative children, four E/F conjugates, thirteen direct oriented cycles, and one short halt. Representative generator validates census counts, bank digest and exhaustion, checks FAR4/5/6, and checks late last-hole queries under the weighted bound. Counts are finite discovery accounting; no accepted disjoint union is inferred.
