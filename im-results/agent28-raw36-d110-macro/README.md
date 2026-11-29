# Raw36 D110 E0=1RF: proved nonhalting by fused-return finite closure

**Status: locally kernel-checked against the original BB6Coverage source objects, 29 November 2026.** The exact partial machine is

```
1RB0LF_1RC0RB_0RD0RA_0LD0RE_1RF---_1LA0LF
```

The sole E1 hole is never queried, for **every compatible completion**. The final theorem is

```lean
BB6.Agent28Macro.Raw36.never (m : Machine)
    (hm : compatible BB6.Agent28Macro.Raw36.p m) : NeverHalts m
```

from the generated module `Raw36D110Fused`. The result removes the last missing candidate key in the later D110 bank reported by [Agent29](../agent29-raw36/README.md); the other candidate classifications and whole-child/parent Cover consumption remain separate source obligations. No global roster decrement or BB(6) value is claimed.

## Proof method: fuse exact return paths before taking a finite quotient

The primitive two-stack abstraction can lose correlations at intermediate control states. Instead a return decision tree reads a bounded prefix of each ray at state A, and its leaves specify a positive exact primitive path with replacement prefixes and arbitrary untouched tails. Reject leaves are the E1 query or a run exceeding the tree's supported length (eight). A rejected branch must be absent from **every** checked abstract row; no empirical run bound is assumed.

For the return equations below, the decisive fusions are:
- D0 with k≥1 always produces `0101 X`, followed by R with k=1. The fused left push is `0101 0^(k−1)1`, right output X, cost k+14.
- D1 with f=0 likewise produces `0101 X`, followed by R with k=1. The fused left push is `0101 1 0^k 1`, right output X, cost k+12.
- D0 with k=0 produces `1101 X`; fuse its next L return, which consumes `1^j 0 b` from the left and produces `b1 0^(j+1) 101 X` on the right, at cost j+12.
- D1 with f=1 remains at A with right prefix `0100` and left push `1 0^k 1`.

These fusions permit the closed relation after primitive and unfused return abstractions failed at the tested parameters. The deterministic untrusted discovery generator uses active inverse push edges and a quotient of consecutive equal zero-gap lengths: left parameters (kind=1, groups=7, cutoff=7, period=2, gap cap=6, delimiter=1); right (1,10,6,2,5,1). It reaches 33,492 distinct abstract return pairs, 575 left stack states, 12,145 right stack states. The independent Lean decision-tree checker validates all possible abstract pops, all output pushes, target row membership and positive costs, starting with blank. The trusted proof does not rely on the quotient formula, discovery algorithm, or finite simulation.

### Exact source bridge

`MacroClosure.lean` formalizes arbitrary finite inverse-edge stack relations and binary lookup trees. `Tree.Sound` requires each accepted leaf to prove the exact `run0` equation for arbitrary remaining rays. `Tree.sound_check` constructs a positive exact run using the checked tree and actual tape witnesses, allowing zero-padding equivalence at the boundaries. `inv_run` lifts this to the original raw machine via `SweepPumping.run_project` and `SparseZipper.zrun_sound`. By induction there are arbitrarily long live source executions from blank; `never` follows via the original `run_append`. This is a generic certified multi-step abstraction, applicable to other literal machines with suitable return decision trees.

`Raw36Macro.lean` supplies the explicit literal and complete finite decision tree. Its `sound` theorem proves every nonreject leaf by kernel reduction with arbitrary L/R, using no search oracle. The final balanced row checker covers all 575 left indices in 61 groups (16 modules). All groups pass ordinary `by decide`. Its `allRows` theorem has only [propext]; final `valid` and `never` have [propext, Classical.choice, Quot.sound].

## Reproduce and consume

Download [fused-source.tar.xz.b64](fused-source.tar.xz.b64); decode and unpack into an empty directory:

```bash
base64 -d fused-source.tar.xz.b64 | tar -xJf -
export LEAN_PATH=/path/to/authenticated/SweepPumping/closure
bash build.sh
```

Requires Lean 4.36.0-rc2, C++17, Python 3. `build.sh` regenerates the exact certificate, balanced data modules, 16 independent finite checking modules, and `Raw36D110Fused.lean`. Import `Raw36D110Fused` for the theorem; an Audit.proven consumer must bind the exact `p` table. The archive contains readable sources and generators; generated data is not stored redundantly. The source artifact was checked locally against the seven-module original closure from [CI 46079464845, artifact 15236094425](https://github.com/FlareZ123/bb6/actions/runs/46079464845/artifacts/15236094425) (ZIP hash f44dc771c8d11189a074979c1ee2061e1b07d75946bc886dbe4fe3af7b0677d5). The local Lean version is exactly 4.36.0-rc2, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a.

Evidence pins (SHA256):
- Decoded source archive: dffbca97117dacf8a0f9727496352af6c181946984c20dd0b324f1938f42429a.
- Deterministically regenerated certificate: 0f32711bcb685f9508645bde653e2599b5ee60875f5f7ee09d7bec8ffeb9fa70.
- MacroClosure.lean: 652c3b5d0a1b47f0427ac74e4a5923d87cf2dbf3ba60a5dddec3d94e1a25a4c8.
- Raw36Macro.lean: a45756d0355505256354c94343a0bbafa37ffaa02ecfffbd32948f238cef8b2e.
- Raw36D110Fused.lean: 42b8cd825848de5d91b1d99a8aad3dae3840e9b85202ba4cf6262b0fbcdd212f.
- Local final olean: 8efcb2abc83f301f5ddfe731853adc7020d7fa1ed2b222cc00d2bdb63e2d967c.
- [Local finite kernel audit](check_all.log): f566f300b016eb39ebf725b5442f20647341d0ba022306516ad8a43f66464bc1.

All 16 groups of modules passed between 07:08:14 and 07:15:39 UTC; final theorem passed at 07:15:40 UTC. Peak measured checker memory was 2.70 GB. No native_decide, sorryAx, new axiom, or external oracle is used. This is a local original-source proof, not a separately dispatched CI producer run.

## Underlying exact unfused A-return equations

At state A let L be the tape strictly left of the head, nearest first, and R be the tape starting at the head, nearest first. Both rays have an implicit infinite zero suffix. X,Y denote arbitrary tails. Concatenation is juxtaposition. The initial pair is (0∞,0∞).

| Condition | New L | New R | Ordinary steps |
| --- | --- | --- | ---: |
| R=1X, L=1^j 0 b Y | Y | b1 0^(j+1) X | j+2 |
| R=0 1^k 0 1 X | 01 0^k 1 L | X | k+3 |
| R=0 1^k 000 X, k≥1 | 0^(k−1)1 L | 0101 X | k+10 |
| R=0000 X | L | 1101 X | 10 |
| R=0 1^k 0010 f X | 1 0^k 1 L | 010(1−f) X | k+8 |
| R=0 1^k 0011 X | — | — | k+4 to E1 query |

Here j,k are arbitrary nonnegative integers and b,f are bits. For every finite-support input exactly one row applies (the k=0 specialization is separate). Every nonhazardous row ends at A without querying E1; no assumption about the hole is needed. These are selected A returns, not necessarily the first A return.

## Derivation

A1 writes zero and moves left to F, which sweeps over the j leading ones on the left, replacing them by zeros; F0 writes one and moves left to A. This yields row 1.

A0 writes one and moves right to B. B1 sweeps k ones to zeros, and B0 writes one and moves to C. C1 writes zero and moves right to A, yielding row 2. In the other case C0 writes zero and moves right to D. D0 scans left over the just-written zero, stopping on the B0-written one; D1 erases it and moves right to E. E0 writes one, moves right to F; F0 writes one and moves left to A. At that intermediate A the head reads one, and another A1/F sweep ends at A on the left of the erased former B0 cell. Its exact cost and resulting word give rows 3–4. In the D1 case, D1 erases the scanned one and moves to E. E1 is the only undefined query. E0 writes one and moves to F; if F1 it erases the bit and moves left to F0, then F0 writes one and moves left to A; if F0 it writes one and moves left to A, followed by the two ordinary A1/F0 actions. This gives row 5 with the same cost in both f cases. The hazard row follows directly after A0, k B1 steps, B0, C0, D1.

The untrusted replay script independently compares the returned full tape and state against primitive simulation on 10,000 consecutive blank-root returns, totaling 30,451 primitive steps. This is a cross-check of the derivation, not its proof.


The initial one-sided right-ray abstraction admitting arbitrary left j,b was not sufficient; it allows spurious hazard paths. The fused two-sided closure resolves the missing correlation with a finite invariant, rather than requiring a conjectural closed-form orbit.
