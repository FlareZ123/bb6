# Incremental SAT-guided FAR discovery across new Raw54 siblings

This is an intermediate discovery method, not a complete child acceptance. E1=0LB has 2,576 exact first-hole census residuals after the original 169-DFA bank and short-cycle search. We have not touched Agent43's E1=0LA line.

## Conflict learning

Fix an orientation and DFA dimension d. The Boolean variables encode one of d destinations for each of 2d DFA edges. FAR saturation uses NFA edges on 6d+1 vertices. Every initial NFA edge has either no DFA premise (unknown transition / halt self-loop) or one assignment of the DFA (right move). Every left-move saturation inference has one DFA assignment and two existing NFA edges as premises. Associate each established NFA edge with the union of the sufficient DFA premises of its derivation. Induction on the finite insertion order proves that any other DFA of the same dimension agreeing on those assignments admits that NFA edge in its own least closure. If zero-labelled edges reach the distinguished halt vertex from the initial vertex, union the supports along the path. Every DFA agreeing with the resulting support fails the certificate, so the disjunction of negated assignments is a sound blocking clause. The fixed blank self-loop can be omitted from the clause. This is stronger than blocking each whole assignment. The SAT solver is incremental, with canonical first-appearance ordering and a per-dimension/orientation time budget. Timeout and negative results are discovery information only, not machine classification.

The positive output is intentionally checked twice by independent representations: emit_far.py recomputes the least saturation using Python arbitrary-precision integers, then generates exact sparse-envelope Lean witnesses. Each verified cover has arbitrary weighted bound B because no compatible completion halts. The SAT search and Python emitter are untrusted.

## Local reproduction

Use the pinned Lean 4.36.0-rc2 archive. From this directory, with its library directory in L:

    g++ -O3 -std=c++17 far_cegis.cpp "$L/lean/libcadical.a" "$L/libc++.a" "$L/libc++abi.a" -lpthread -o far_cegis
    ./far_cegis INPUT_TABLES BANK_CODES OUTPUT.tsv 6 0.12
    python3 emit_far.py OUTPUT.tsv gen 6 Raw54NextCegis

Input is one underscore-separated partial machine per line; bank codes have orientation digit followed by 2d base-36 destinations. A normal CaDiCaL IPASIR library can also be linked directly. Compile generated modules separately with the accepted Raw54FARSparse dependency closure on LEAN_PATH.

The literal sample.tsv contains three previously unresolved E1=0LB partial tables, each with a five-state DFA of orientation 1. Local Lean generated Raw54NextCegisTest0000.covered successfully, with precisely propext, Classical.choice, Quot.sound. The source generator was invoked as `python3 emit_far.py sample.tsv gen 6 Raw54NextCegisTest`. The resulting source SHA-256 is 5a54ba4262845dbf57021215fd2b86191e714af368e375ae06dd1d2d97ea5067. These three cylinders are distinct and each has 25 normalized completions. Full roster closure remains open. 
