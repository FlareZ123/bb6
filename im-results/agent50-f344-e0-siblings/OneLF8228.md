# 8228: phase-aware pushdown certificate and exact macro reduction

**Current status:** the exact literal now has a frozen, independently replayed two-DFA safety witness ([JSON](OneLF8228PDS.json), [Lean emitter](emit_8228_pds.py)). The phase-aware summary on the reflected left (physical right) stack uses width 3, last three block runs, cutoff 2 and period 2; exact opposite-stack P-automaton saturation follows Agent30's `pds_descriptor.py` and `f17_pushdown.py`. This discovered pair has 129/244 physical left/right states, 8,698 reachable control/summary states and 464 learned inverse-push edges. Python and independent JavaScript fixed-point replays of the **frozen total DFA arrays** reach no undefined transition. SHA-256 `78ead6c4fc8673493d80d8a9a85d2f34cc37e51feda9631e7434c278f8c895e2`. This is a finite inductive safety certificate for all compatible completions, original-source Lean accepted via `RadixBiDFA` in [47879425071](https://github.com/FlareZ123/bb6/actions/runs/47879425071), theorem `BB6.Agent50OneLF8228PDS.never`, artifact 16086423082 (standard-axiom audit passed); it is not merely a bounded concrete orbit. The 1LF receiver is wired to consume the exact saved row 8228 at cap 14,413. Full parent receiver [47879463520](https://github.com/FlareZ123/bb6/actions/runs/47879463520) is in progress; no parent/global decrement yet. The prior macro approach below is retained as a separate structural analysis; its authentic terminal-pump entry is still unproved. The conditional pump itself passed original-source gate 47867042010.

Table `1RB0RC0LA0RA1LD1RB1LE---1LF0LD1RA1LB` (D1 hole). At primitive step 5 the blank run is E([],11). In A, L excludes the scanned cell and R includes it; in E, L includes the scanned cell and R excludes it. All words are nearest-first. Each row is an exact prefix replacement, with arbitrary unchanged suffixes on both stacks. See OneLF8228.lean. The ten main identities compiled locally against the exact copied primitive zipper definitions. The explicit implicit-zero boundary cases are included for the original-source gate.

| state | L prefix | R prefix | next | L replacement | R replacement | cost |
|---|---|---|---|---|---|---:|
|A|ε|111|A|010|ε|3|
|A|ε|01|A|01|ε|2|
|A|ε|10|E|ε|11|3|
|A|ε|00|E|ε|11|5|
|A|ε|110|E|0|11|6|
|E|10|ε|E|ε|10|2|
|E|0100|ε|E|ε|1111|8|
|E|0101|ε|E|ε|1111|6|
|E|00|ε|A|1|1|2|
|E|011|ε|A|0|11|3|

The only uncovered E prefix is 11, which is unsafe. The A prefix rules cover all possibilities with implicit zero padding. Arbitrary right strings are not safe: abstracting away the right stack permits a spurious left bad prefix via rules 8,0,4,8,2; thus left-only induction is insufficient. Small independent two-stack finite-state SAT/closure searches did not yield a certificate.

## Partial return map, not a closed invariant

At left-empty E homes, encode R as the positive lengths of one-runs separated by a single zero. Define U(a)=6a+1 and V(b)=6b+5. A derived return map for the case where a first V is encountered after U's is:

    [5,U(a1),...,U(an),V(b),x,...]
       -> [5,1,5^a1,...,1,5^an,1,5^b,x+6,...]

Here 5^a denotes a list of a copies of the number 5, not exponentiation. The derivation uses A pushing X=010 for 111 and Y=01 for 01, followed by E removing pairs of X and producing a run of five ones separated by zero. The terminal sweep (no V before the last even run) needs separate analysis. Do not infer the full invariant from this map: arbitrary odd-run words can hit the hole.

Observed exact macro homes include [5,1,1,1,13,12] -> [1,1,13,5,5,1,12] -> [7,13,5,5,1,12] -> [5,5,5,11,5,1,12], followed by repeated first-V reductions. A symbolic recurrence after that reduction gives [5,1^27,31,12], then three frontier returns give [5,5^10,11,5^4,1,12], then [5,1^64511,97,12]. These are leads, not a proof of the terminal case or never-halting. Useful next direction: prove the terminal transducer and a typed gap/run grammar akin to the completed 34324 invariant rather than continuing primitive simulations.

## Conditional terminal pump (2026-12-07 16:28 UTC)
For arbitrary L, E(001011 L,111110111111) returns to E(001011011 L,111110111111) in exactly 43 primitive steps, by `terminalPump` (local exact copied-semantics kernel check). The macro sequence is 8,0,0,1,0,4,8,0,3,7,5,7. This explains the apparently endless terminal sweep observed for the prepared home [5,1,1,1,7,6], which enters the pump at macro step 30. It is not yet a blank-start proof: authentic reachable terminal states with c=1 and a>0 must be established, or a more general invariant found. The prepared c=1 case with a=0 can return normally, so distinguish the cases.

Original-source macro-bank gate 47866435114 passed. Conditional terminal pump source gate 47867042010 also passed. New empirical terminal-basin lead: for [5,1^n,6a+1,6], 0<=n<=11 and 1<=a<=4, the exact macro interpreter first reaches E(001011 L,111110111111) after n+2a+25 macro transitions in all 48 samples. Prove this entry uniformly by arbitrary-tail sweeps, then investigate reachability of c=1 on the authentic recurrence. This is finite evidence only. Full 1RA parent job 47865777780 remained in progress at 16:29 UTC.
