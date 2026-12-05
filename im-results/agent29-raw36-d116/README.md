# D116 direct-child closure

D1=1LE: `1RB---_1RC---_0RD---_0LD1LE_------_------`. The exact census run 46122807180 artifact 15254289930 (ZIP SHA256 e0ae293da66400f84a3ab41f30a94db16a94ab9d4075f7fcda8ea1d635b34da1) contains 11,864 OPEN keys. Recent transfer 46330162662 succeeded with 7,960 FAR and 3,729 structured candidates; 175 residual. Artifact 15336888829 SHA256 595be5c5121116f98c84e3464b7f01d4a96ed9c1db2768c109b6c000dd6e98c9. Residual run 46330531363 artifact 15338120809 SHA256 5b17bf7dd6364f65c90951c3f7e63c09a58f794198623e2f60a64b6eca650753 found 145 further candidates (including 25 late holes); 30 remained.

**11 of those 30 exact residual keys now have checked universal nonhalting theorems; 19 remain.** The [exact bank](manual-extra-d116.json) maps each covered literal to its theorem. [Remaining keys](residual-19.txt) is the subtraction from the authenticated residual artifact, not a new census. Neither a full D116 Cover nor a Canonical37 decrement is claimed.

## Arbitrary-tail counter proofs

- [D116BinaryTrio.lean](D116BinaryTrio.lean), commit bd1f48a8be1e5044350ce7d1931cb4388b1785bb, blob 568b67f526d9cf5ea6a84522fafed7dd77ac888c: three exact F1 variants LC/LD/RD have an arbitrary-tail binary-carry macro, incrementing the unary right word. Its cost obeys c(0)=29 or 31, c(n+1)=2c(n)+5; positive root returns cost c(n)+3. Original SweepPumping compiled locally with Lean 4.36.0-rc2, only propext and Quot.sound.
- [D116TernaryCounter.lean](D116TernaryCounter.lean): eight exact F1-hole A1/B1 variants. A unary left frame drains a ternary digit stack through three arbitrary-tail macros, with exact epoch recurrence c(n+1)=3c(n)+8. Actual blank entries are checked. The original source-closure [run 47527436940](https://github.com/FlareZ123/bb6/actions/runs/47527436940) passed the shared axiom gate (artifact 15936205871). [Proof explanation](D116TernaryCounterCandidate.md). This replaces the earlier simulation-only candidate status.

## Next missing proof

Close the 19 exact residual keys with new symbolic certificates, then consume the complete exact bank in the D116 original-source Cover. The original 145 recovered candidate certificates still require their source parent-tree acceptance; the 11 checked manual leaves do not establish that acceptance. D116 is the Raw36 D1=1LE direct premise.
