# H215: counted arbitrary-tail sections

Literal `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`, A1 halt, selected unresolved Raw15 premise H215. Intermediate work, not a decision. Upstream structural stack closure at cryptids pin 6956fc57fe2e381f16b668471b138e89271cbf92 does not establish a verdict.

## Exact local Lean identities

H215Macro.lean uses nearest-first infinite tapes; displayed state/scan constructors exclude the scanned cell from both arguments. Write P=01, V=10, J=111, Z=101, K(W)=0101 W, S=110110. Superscripts are repetitions, U,W arbitrary tails. Each arrow is a counted run of the literal ordinary transitions.

- B1(P^k J^j U; V^a 0 W) -> B1(P^k U; V^a 0 Z^j W), cost j(6(k+a)+9).
- C0(V^k J^j U; W) -> C0(V^k U; Z^j W), cost j(6k+9).
- C1(V^k J^j U; V^(a+1) 0 W) -> C1(V^k U; V^(a+1) 0 Z^j W), cost j(6(k+a)+9).
- D0(V^k J^j U; P^a 00 W) -> D0(V^k U; P^a 00 Z^j W), cost j(6(k+a)+15).
- B1(P^(k+2j) 00 U; K W) -> B1(P^k 00 1^j U; K Z^j W), cost j(6k+6j+15). Dominant double-zero-defect drain: its induction sums variable-length shuttles, eliminating a quadratic number of individual movements.
- A0(11 P^k U; S^j W) -> A0(11 P^(k+3j) U; W), cost 14j.

Lean 4.36.0-rc2 accepted the local macro proofs and transport with only propext and Quot.sound; local transport used exact copied Frontier definitions, not the complete upstream module. Manual CI checks the transport against the actual tracked Frontier.lean. run_transport is the generic exact bridge, including any subsequently proved counted identities. No sorry or native_decide.

## Experimental accelerator

A fixed-horizon local run on 2026-12-04 reached exactly 100000000000000000000 ordinary steps, D0 at head -8971670, support [-24775492,984], 217003513 accelerator events, 281 A0 edge returns; no halt. This is computational evidence only; not a weighted bound, nonhalting proof, or a new BB6 lower bound. Counts beyond representable tape/clock limits are unsupported.

## Next mathematical target

Close a parametric return system at A0(11 L; 1 blank). Actual first such edge occurs at time 104 in the simulator, with L=(01)^4 001. Edge samples show pure alternating, alternating plus unary, and more complex defect tails. Do not assume a broad regular edge invariant: prepared A0(1101110101001;1 blank) halts after 311 ordinary steps; A0(110101011101001;1 blank) returns after 93 steps with a triple-zero defect. Those are prepared configurations, not the blank orbit. The candidate pure residue family is now proved below. These section families do not yet constitute complete closure.

Reproduce with `g++ -O3 -std=c++17 rope.cpp -o rope && ./rope macro 100000000000000000000 1000000000 120`. The reference raw mode executes individual steps. The fixed-horizon endpoint and macro counters are in horizon.txt. The hash field is not computed beyond two million support cells (nor for sig(false)); the default printed value is not a tape hash in those cases. Use only finite horizons within the 64-bit tape-length/head and 128-bit clock limits. This is a research simulator, not a certified evaluator.

## Parametric section returns (local Lean accepted, source CI in progress)

First source CI [47375237692](https://github.com/FlareZ123/bb6/actions/runs/47375237692) accepted the counted shuttles and generic transport against the actual tracked Frontier.lean. New H215Section.lean proves, with only propext and Quot.sound:
- P(k)=A0(11 (01)^k;1 blank), R(k)=A0(11 (01)^k 001;1 blank). P(6n+5) -> R(6n+7), cost (3n+2)(18n+33)+37n+85.
- R(6n+1) -> R(6n+4), cost (3n)(18n+21)+37n+73.
- A0(11 (01)^(4n+8) 00 U;1 blank) -> A0(11 (01)^(3n+9) 1^(2n+1) U;1 blank), cost (2n+4)(12n+39)+14n+59, arbitrary untouched infinite U.
- Blank reaches R(4) after exactly 104 ordinary steps (axiom-free relative source theorem).

H215SectionTransport.lean lifts all of these to the original absolute source semantics. Local compilation succeeded using the exact copied Frontier definitions; a second source CI checks the new modules. The section rules are infinite families, not a proof of infinite iteration of the actual seed. In particular R(4) itself is outside the arbitrary-tail 4n+8 domain, and other branches are open.
