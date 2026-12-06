# OLF hard leaves: exact unbounded return systems

**OLF1LB/14 is now proved nonhalting for every completion** by the [packet/carry physical bridge](Raw55OLF14Bridge.lean), accepted [47587159684](https://github.com/FlareZ123/bb6/actions/runs/47587159684); see the [mathematical result](../../results/2026-12-06-raw55-olf14-packet-carry-agent9.md). OLF1LE/990 remains open. Both original-source Lean macro modules compile using only standard axioms. The following return systems remove all finite-return-length approximations.

## OLF1LB/14
Literal 1RB1RE1RC0LA0RD0RA1LD0RE0LB0LF1LB--- (F1 hole).
Use B0 sections, far-to-near left word, marker a, and nearest-first right word; untouched left/right contexts are arbitrary. B0 blank entry is 1a after one primitive move. Accepted source [Raw55OLF1LB14Return.lean](Raw55OLF1LB14Return.lean), gate [47524305655](https://github.com/FlareZ123/bb6/actions/runs/47524305655).

| Input | Output | Cost |
|---|---|---:|
| a010 | 10a0 | 4 |
| a011 | 1a10 | 5 |
| a100 | 101a | 3 |
| a101 | 11a0 | 8 |
| a110 | 11a0 | 6 |
| 0a00 | 11a0 | 15 |
| 0 1^(k+1) a00 | 1a 0^k 101 | 9+3k |
| a111 | F1 first query | 4 |

The only unbounded branch is the leftward carry, proved by sweepL. Padding with zeros covers arbitrary finite tapes. The full B-section has nine safe bounded return rules and one unsafe branch, but eliminating B1 returns gives the cleaner B0 system above.

## OLF1LE/990
Literal 1RB---1RC1RB0RD1RA1LD0RE0RB0LF1LE0LF (A1 hole).
Use E sections with head markers a (0) and b (1). Authentic entry 10b1 after six primitive steps. Accepted source [Raw55OLF1LE990Scan.lean](Raw55OLF1LE990Scan.lean), gate [47523548773](https://github.com/FlareZ123/bb6/actions/runs/47523548773). For w in (1|010)*, n = |w|, h(0)=a, h(1)=b:

| Input | Output | Cost |
|---|---|---:|
| a w000 | 0 1^n 0 b1 | n+6 |
| a w001v | 0 1^(n+1) 00 h(v) | n+4 |
| a w011 | A1 first query | n+3 |
| v 0 1^k b | h(v) 1 0^(k+1) | k+2 |

E0 scan chooses tokens greedily, so the caps 000/001v/011 exhaust finite zero-padded input. E1 finds the next left zero, then consumes a further bit. The induction is over token sequences or arbitrary ones-run length, not a sampled bound.

## Exact parametric language closure
The [discovery checker](discover_parametric_14_990.py) represents each rule family by a source/target base, a finite alphabet of synchronized source/target loop tokens, and terminal pairs. For each DFA state reachable by an arbitrary binary prefix, BFS the product graph over synchronized loop pairs. At each pair, append terminal words. Reject unsafe source suffix languages with nonempty acceptance; for safe pairs test right-language inclusion via the usual finite product search over arbitrary binary suffixes. A complete pass certifies closure for *all* repetitions and contexts, independently of simulation length. The program also checks entry and both zero paddings. The generic synchronized-loop language preservation theorem is now original-source accepted: [CorrelatedLoop.lean](CorrelatedLoop.lean), gate [47525022602](https://github.com/FlareZ123/bb6/actions/runs/47525022602). It proves arbitrary repetitions of source/target token pairs preserve contextual acceptance when a finite product relation and terminal inclusion checks pass. For 14 the successful route is a stronger packet language and exact binary carry, not a raw-bit DFA. For 990, synthesize a concrete inductive language or stronger symbolic return and connect it to physical blank-equivalent execution.

Discovery observations: phase-tagged finite n-grams work for the solved 2133/2135 but did not yet close these machines. For 14, contracting B1 substantially delays counterexamples: an experimental width-28 B0 search reached 190 saturation rounds before admitting an unsafe a111 context. This is a spurious abstract witness, not a reachable-machine halt. For 990, pure bit and run n-gram variants likewise admit spurious 011 contexts. A finite backward-safe DFA for the uncontracted B-return system grew from 82 states at horizon 10 to 35250 at horizon 60, without stabilization. Do not confuse these failed abstractions with evidence of a real first query. Stronger relational/grammar invariant synthesis is needed. The exact return systems above should be reused instead of re-deriving primitive scans or repeating bounded simulations.
