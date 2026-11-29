# Raw49 C80/800358: an all-completions binary-counter nonhalting cylinder

## Theorem

Consider the six-state, two-symbol partial machine

\(\texttt{1RB---\_1RC1RF\_0RD1LE\_1LD1RC\_1RA0LE\_0RC0RE}\).

Its transition table is:

| State | Read 0 | Read 1 |
|---|---|---|
| A | 1RB | undefined |
| B | 1RC | 1RF |
| C | 0RD | 1LE |
| D | 1LD | 1RC |
| E | 1RA | 0LE |
| F | 0RC | 0RE |

**Every total machine compatible with this partial table runs forever from the blank tape.** The sole undefined entry is A1, and the blank-start orbit never depends on its completion.

## Exact counter/sweep orbit

Use the repository's zipper-stack convention, with the scanned cell first in each stack. Let

- \(Z(k)=0^k\);
- \(P=0011\);
- \(\operatorname{enc}(w)\) replace each bit of \(w\) by three copies of that bit;
- \(\operatorname{inc}(w)\) increment the finite little-endian binary word \(w\), extending it on overflow;
- \(\operatorname{lead}(w)\) count the initial 1s of \(w\) (the low-order carry length).

Define the section configuration
\[
C(n,w)=\langle A,[0,1],0^6(0011)^n0^5\operatorname{enc}(w)\rangle.
\]

The source proof establishes the exact parametric recurrence, for every \(n\geq0\) and every finite binary word \(w\):
\[
\operatorname{run0}(\text{table},\,118+18n+8\operatorname{lead}(w),\,C(n,w))
=\operatorname{some}(C(n+1,\operatorname{inc}(w))).
\]

This is not a bounded simulation: the proof decomposes the transition sequence into a setup, a rightward block sweep, a carry/erase phase, a leftward sweep, and a final return. The carry lemma is by induction on arbitrary \(w\), including the all-ones overflow case.

The authentic blank run reaches \(C(1,[1])\) after exactly 124 primitive steps. Set \(w_0=[1]\), \(w_{k+1}=\operatorname{inc}(w_k)\), and \(C_k=C(k+1,w_k)\). The recurrence gives an infinite sequence of defined runs from \(C_0\). Every macro has positive cost; along the actual blank-start sequence \(n\geq1\), each macro costs at least 136 steps. Thus the partial machine's blank orbit never queries A1 and never halts. Every compatible total completion follows this same orbit.

## Formal verification

- Exact source: [Raw49C80Counter.lean](../im-results/agent7-raw49-transfer/Raw49C80Counter.lean), theorem **BB6.Agent7Raw49C80Counter.never**.
- Reusable sweep semantics: [SweepPumping.lean](../im-results/agent31-three-hole-tnf/SweepPumping.lean).
- Lean 4.36.0-rc2 source gate: the **witnesses** job in [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926) succeeded and uploaded the compiled common witness closure as [artifact 15315447411](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15315447411). The workflow compiles this source against the accepted Progress97 dependency objects and rejects nonstandard axioms, sorryAx, and native_decide.
- The source's axiom audit for growth and never reports only propext and Quot.sound.

The recurrence replaces the earlier proposed constant 84-step C80 pump in the separate Agent19 dossier; that recurrence was withdrawn because it does not match the actual orbit. The current theorem uses the variable cost \(118+18n+8\operatorname{lead}(w)\) and the exact binary carry.

## Scope

This is a complete all-completions nonhalting theorem for one one-hole residual (literal key 800358) inside the seven-hole Raw49 parent. It is not itself the complete Raw49 parent Cover. That separate 95-child parent Cover is now source accepted at weighted bound 7,014 in the [Raw49 parent result](2026-11-29-raw49-seven-hole-parent-cover-agent7.md). Global Canonical37 membership/consumption remains a separate obligation; this leaf theorem does not establish a universal BB(6) upper bound. See the [Raw49 transfer dossier](../im-results/agent7-raw49-transfer/README.md).
