# Kernel-checked symbolic sweep bank for Raw54 E1=1RD

A deterministic synthesis pass on the 187 one-hole tables in the complement of the durable 440-FAR ledger found 163 positive affine-return certificates. All 163 individual checks and all 28 six-record shards passed Lean 4.36.0-rc2 against the exact repository checker Raw54SymbolicSweep (blob c34b96a0b798a0f5106937756511cb50fb9c8035) and the original-source dependency slice 15258411262. The combined theorem BB6Coverage.SymbolicSweep.Bank.All.covers provides a Cover (WeightedBound B) for every bank record and arbitrary B; its axioms are propext, Classical.choice, Quot.sound. All.count proves the bank contains 163 records. This is local original-source kernel verification, not a new CI acceptance receipt.

The input roster is preserved literally in remaining187.txt. It is the ordered difference of remaining242.tsv and master.tsv in artifact 15268120290. Each table has exactly one unassigned slot; the successful records are distinct and have 4,075 ordinary completions in aggregate. No claim of additional disjointness from the separately reported five FAR records or SixBlock proof is made. The original 1RD parent-tree graft and old lasso closure remain outstanding. No global Canonical roster decrement follows.

The discovery method simultaneously aligns three exact zipper configurations with a repeated-block insertion. It uses two observed traces as a search filter for the affine clock of a symbolic return; every literal bridge, block transfer and periodic cut is independently checked by the existing Lean theorem for all repetition counts. Neither a finite trajectory nor the Python search is trusted as a proof.

Reproduction from this directory:
1. python3 synth.py remaining187.txt census.jsonl 5000 (start with absent output).
2. python3 emit_bank.py census.jsonl gen 6.
3. With the pinned original-source Lean dependency directory on LEAN_PATH, compile ../Raw54SymbolicSweep.lean, Raw54SymbolicBank.lean, and the 28 generated Raw54SymbolicBankPartNN.lean files, then Raw54SymbolicBankPartAll.lean. The shard checks use decide +kernel and do not require native_decide.
4. Expected SHA256 of remaining187.txt: 810e740b87b80a376eaf8a7de67aaf97a7b04e39a82ad1786e90808ebadba28c. Expected SHA256 of census.jsonl: ade746d5c319990b51271352b90677585930b3eafd2d904b86d4e23522893ecd.

The exact unresolved zero-based indices in this bank are 25,48,56,58,66,69,70,75,78,79,80,81,95,96,102,107,126,145,170,177,178,179,180,181. Some have independent accepted proofs; remaining cases should be investigated with multi-block or non-affine returns rather than repeated one-edge FAR mutation.
