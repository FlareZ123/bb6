# OneREOneLA: shared seven-literal binary counter

Rows 8, 9, 35, 36, 68, 98 and 100 of the frozen OneLA frontier (discovery-onere-47467721478/1LA.json) share one inductive return proof.

Use nearest-first zipper lists, T(m)=0 followed by m ones. At E(T(n+4),R), for arbitrary finite right list R, the machine returns to E(T(n+6),inc R), where inc is least-significant-first binary increment with blank extension. The exact primitive clock is 6*n + bias(v) + 2*lead(R), where lead counts initial ones. Biases in row order: 34,32,38,36,36,34,32. Each seed is reached at 6 steps with n=0 and R=[].

The common subsystem has Cgrow (five steps, consumes one right zero and extends the left ones by one), and Ccarry (13+2*lead(R), with a right D sweep and left B eraser). These combine to process C(T(3),1 0^n 11 R). The variant-specific prefix is isolated from this common core. Five variants enter the B eraser; the two others enter the F eraser. All proofs quantify over arbitrary n and R, not finite sampled orbits.

Raw30OneREOneLACounter.lean contains the seven exact tables, inductive scans, common carry, parameterized return, positive clock, seed, and never_of_growth adapters. Local Lean 4.36.0-rc2 accepted the recurrence and iteration with the copied exact zipper definitions; original-source coverage bridge is gated by CI OneREOneLACounter. No parent cover or global ledger reduction is claimed. Row [25](OneREOneLAR25.md) is now original-source accepted (run 47755378611). Remaining unresolved research candidates from the earlier manual roster are 39,40,60,95; rows 33,41,67 have separate source candidates/gates that must be consumed according to their exact receipts. The 43 block and 46 late candidates still require exact integration. No complete 1LA Cover.


Row 95 original-source theorem `BB6.Agent32Raw30OneREOneLAR95.never` accepted in run [47758583881](https://github.com/FlareZ123/bb6/actions/runs/47758583881), pinned source `34654117f65919d6f9684818971418b17ac8cde7`, artifact `16033317542`, ZIP SHA256 `0f10650ac873158341fca82d79577a5614de6cd251a6137dbaebe6cbce91796e`. The compiled proof uses the existing Raw45PadZipper equivalence bridge and standard axioms only. This eliminates all 25 F0 completions of row 95; no receiving child Cover or global decrement yet.
