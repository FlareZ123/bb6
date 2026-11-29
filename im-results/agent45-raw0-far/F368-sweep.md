# F368: exact pair-data sweep reduction (Agent45, 2026-11-29)

**Status:** mathematically exact, locally kernel-checked partial progress; not a nonhalting certificate. Canonical37 remains open. The outstanding obligation for this particular machine has been reduced to totality of an explicit two-boundary process, with arbitrary-length regular-prefix sweeps proved. Do not mark F368 or its parent Raw0 solved.

## Input and semantics

Table `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, with D1 the sole hole. For the halt completion, F368Macro.lean defines infinite Boolean tapes in nearest-first order. A(L,R) has the head at R[0]; D(L,R) has the head on a known zero immediately before R. L begins at the cell left of the head. Variables L and R below are arbitrary infinite tails. The exact primitive transitions between boundaries are:

| Input | Output | Primitive steps |
|---|---|---:|
| A(L,b1R) | A(0!bL,R) | 2 |
| A(L,b0R) | D(L,0R) | 2 if b=1, else 4 |
| D(010L,R) | D(L,101R) | 3 |
| D(011L,R) | halt (none) | 4 |
| D(10bL,R) | D(L,011R) | 5 if b=1, else 7 |
| D(00bL,R) | A(010!bL,R) | 7 |
| D(11L,R) | A(000L,R) | 5 |

Here !b denotes complement. A starts at (blank,blank). The macro is deterministic, and each successful iteration advances at least one primitive step. Theorems `F368.macroRun_sound` and `F368.no_primitive_halt_iff` give exact time-accounted simulation and equivalence to macro totality. F368Coverage.lean projects actual BB6.Coverage configurations to these relative tapes, checks every transition, proves `source_nonhalt_iff_macro`, and proves `nonhalt_completion`: macro totality implies every completion of the D1 hole never halts. The bridge imports the canonical BB6Coverage.lean, not a substitute model. A proof of totality would therefore discharge all completions of this one-hole partial table.

## Pair-data reduction

Encode data bit x on the left as physical pair 0x, written P(x). The buffered right output of a data string xs is E(xs,R), defined by folding xs left to right, prepending (!x)1 for each bit. Thus `Aemit` proves that A converts the entire buffer back to P(xs) in exactly 2*length(xs) primitive steps, for any untouched tails.

F368PairSweep.lean proves these exact D rules:

* `Dpair11`: 11x consumes three data bits, emits 101; cost 8 (x=1) or 10 (x=0).
* `Dpair10`: 10x becomes 1!x and emits 1; cost 12.
* `Dpair0`: 0x turns to A, replacing the consumed prefix by P(11) followed by physical bit x. Cost 7.
* `Dcarry`: 10 1^n 01 is entirely consumed and emits 1^(n+2)01, for arbitrary n, cost 12n+20.
* `Dtriples`: (111)^k is entirely consumed and emits (101)^k, cost 8k.

In token notation a=P(1)=01 and b=P(01)=0001, define G(k)=a^(3k+1)b. The key theorem `DgoodPair` is the arbitrary-tail identity
```
D(G(k)G(j)L,R)
    -- 8k+36j+44 primitive steps -->
D(L,E((ab)^k G(j+1),R)).
```
In E here tokens denote their data-bit strings (a -> 1, b -> 01). Output is again a concatenation of regular G runs, since ab=G(0). This gives an induction step over arbitrarily many regular prefix runs with no bounded simulation assumptions.

## Remaining mathematical obstruction

An A-at-right-end configuration can be processed by D from left nearest-first, then by A back across emitted data. Most observed left words decompose into a and b; occasional odd physical bits c=1 create parity defects. Runs of a between b's usually have length 1 modulo 3, with deviations concentrated near the far end. The regular-run theorem proves why a long prefix of those runs is preserved; it does not bound or classify the suffix anomalies. In particular D on 011 is genuinely fatal. A valid solution must prove an inductive suffix invariant that avoids it, or exhibit a real halt. Finite observations are not a proof.

## Reproduce

Use Lean 4.36.0-rc2. Put the three new files alongside BB6Coverage.lean obtained by base64 decoding and xz decompressing im-results/agent13-coverage/BB6Coverage.lean.xz.b64. In that directory set LEAN_PATH=. and run:
```sh
lean -o BB6Coverage.olean BB6Coverage.lean
lean -o F368Macro.olean F368Macro.lean
lean F368Coverage.lean
lean F368PairSweep.lean
```
Local checks succeeded; printed axiom dependencies contain only propext and Quot.sound. No sorry or unproved axiom is introduced. No additional CI workflow is needed. Commits 199530546750eeeb83972095fcb8a94c87082c2a, 2472b49606a3ae15166e741fde816f6e78ff681a, 7eecb9683f03b38cb2d89d6557848d7ee965e7f2.

## Certified complete aligned returns and marker shape (11:08 UTC)

The subsequent modules extend the initial sweep reduction:

- F368Round.lean (`0543d54697bcd859b77fd97e88eb61c0ad2b63c4`): for **every** finite pair-data list xs and arbitrary right tail r, D(P(xs)0^infinity,r) returns in positive finite time to A with the original right tail r. In particular each pair-aligned A-at-right-end configuration returns safely to A-at-right-end. This is a one-round property, not an invariant under repeated returns.
- F368Marker.lean (`12772b2ff4893155b0905bb9f8e3f0a36d69e771`): D on exposed aac (c = a single physical one) erases c and replaces aac by aaa in exactly 19 primitive steps, without touching either tail. D on exposed ac is fatal in four steps. DgoodPrefix composes arbitrarily many pairs of regular G runs; DgoodMarker performs the entire scan, marker erasure and return sweep when aac follows such a prefix.
- F368PairTransducer.lean (`b1ca27bb1ec3e2b349f1696b186237e007fd68ca`): `pairScan` is an executable, structurally length-decreasing exact transducer; `pairScan_round` proves its resulting tape P(front) ++ [defect] ++ P(back) ++ zero padding and exact primitive time. It requires no simulation fuel. It handles **every** finite Boolean data list, including input outside the observed token language.
- F368FrontShape.lean (`c2918a94264358f781408d3b9474b9692450c2f7`): `pairScan_front` proves that front is a concatenation of positive a-runs followed by b, then exactly aa; if the input begins with a data 1, at least one complete run precedes aa. `pairScan_cost` bounds the D-to-A return by 14*length(xs)+23 primitive steps (plus 4 for the initial A-to-D).
- F368BackShape.lean (`59e6a450fcf2aaf669750d05f7dbc75833f0feae`): `pairScan_origin` proves that the turn consumes either blank padding or an untouched zero-bit pair and original suffix, even in the presence of a carry. `pairScan_token_back` specializes to token words over a=01,b=0001: a zero defect is only blank padding, and a nonzero defect is exactly one c marker with untouched a/b suffix.

These imply that any aligned a/b input returns either to another a/b word or to an a/b word with precisely one marker directly after the final aa of the emitted front. Arbitrary a/b words and arbitrary one-marker words are **not** a closed nonhalting class. Exploratory exact-macro experiments falsified several broad candidate invariants: the a/b word bbbbb evolves in four rounds to aaaaabaacaac, which has a fatal subsequent round; aaaacaa itself is immediately fatal after its initial a^3 block is consumed. The condition "one marker preceded by a run of length 2 mod 3" alone does not guarantee preservation: aaabaacaa returns to abaacaacaa, with two markers. The actual blank-start orbit has much stronger correlations among preceding runs. A useful next task is to prove a restricted grammar for those correlations, not to assume that arbitrary token words are safe.

Additional local reproduction after the initial commands:
```sh
lean -o F368PairSweep.olean F368PairSweep.lean
lean -o F368Round.olean F368Round.lean
lean F368Marker.lean
lean -o F368PairTransducer.olean F368PairTransducer.lean
lean -o F368FrontShape.olean F368FrontShape.lean
lean F368BackShape.lean
```
All six modules in this extension were checked with Lean 4.36.0-rc2. Axiom audits reported propext and Quot.sound only (the exposed marker erasure is axiom-free). These files reduce the remaining proof to a marker/suffix reachability invariant; they do not discharge the leaf.

## Direct completion interface and marker congruences (11:12 UTC)

F368ReturnInvariant.lean (`9981c82a3b7ccecfab941c6f76e724bd18ed2086`) gives the exact remaining sufficient condition in source semantics: find a predicate Inv on infinite left tapes, prove Inv(blank), and prove ReturnClosed(Inv), i.e. each member admits a positive-time safe return to A at right blank with a left tape again in Inv. Then return_closes_completion proves every D1 completion never halts. For aligned input, aligned_return_closed uses the proved pairScan_round, requiring only successor membership. There is no need to reprove the original TM correspondence.

F368MarkerRuns.lean (`a0c15cd4c7b467894f704302ce2ada964b724f88`) proves arbitrary marker-run congruences. An exposed a^(3k+2)c returns safely with output (ab)^k aaa and unchanged tails; a^(3k+1)c is fatal after 8k+4 steps. Any even list of regular G runs can precede the safe exposed marker (DgoodTripleMarker). Odd regular-prefix parity and more general intervening irregular runs remain open.

These last modules also passed local Lean kernel checks, propext/Quot.sound only. Compile F368Coverage, F368BackShape and F368Marker to .olean before checking F368ReturnInvariant and F368MarkerRuns. No full-machine nonhalting claim follows without the invariant.
