# Raw30 / ZeroRE / 1RD row 90: unbounded nested packet recurrence

Machine `1RB---1RC1LF0RD0RE1LB0LD1RD0RC0LC0LA`, discovery row 90 of [1RD.json](discovery-46865799811/1RD.json). The only missing transition is A1. The proof below shows the blank computation never queries A1, hence every completion of this partial machine is nonhalting. Paper proof by finite local transition identities and nested induction; accepted by Lean 4.36.0-rc2.

## Notation and local identities

Write q(L,R) for the state and two tape strings, nearest end first, L strictly left of the head, R including the scanned square. Both strings have implicit zero tails. A displayed finite transition sequence applies to arbitrary suffixes L,T where present. Let X(p)=00 1^p and Y(p)=0^(p+1)1 for positive odd p. For lists P, write X(P),Y(P) for concatenation in list order.

The literal transition table yields these identities (cost in transitions):
* C(L,11T) -> C(00L,T) (2).
* C(L,00T) -> C(1L,1T) (3).
* C(L,empty) -> B(01L,11) (6).
* B(01bL,1T) -> B(L,b100T) (7), b=0 or 1.
* B(bL,0100T) -> B(L,b1001T) (11), b=0 or 1.
* B(00L,1T) -> B(L,011T) (4).
* B(L,0T) -> C(1L,T) (1).
* C(L,1T) -> E(0L,T) (1).
* E(L,00T) -> B(L,11T) (2).
* B(1,11T) -> A(empty,0011T) (2).
* A(empty,0011T) -> C(11,11T) (2).

The companion script checks these fixed local segments with opaque suffixes. They never query A1.

**Scan:** C(1L,1^(m+1) X(P)) -> B(01 Y(reverse(P)) Y(m) L,11), for positive odd m and all finite lists P of positive odd numbers. Repeated C-pair moves consume the first even run, producing Y(m) on the left. If P is empty, the six-step blank rule finishes. Otherwise C(00T) inserts a 1 before the next odd run and inserts a 1 on the left, starting the next even-run scan. Induct on the remaining list.

**Pop:** B(01 0^(2a)1 L,11 X(P)) -> B(L,11 X((2a+1)::P)) for every a>=0. For a=0, use the seven-step b=1 rule. For a>0, the seven-step b=0 rule leaves B(0^(2a-1)1L,0100 1 X(P)); repeat the eleven-step b=0 rule 2a-1 times, then b=1 once. Total 7+22a.

**Drain:** For every even a>=2 and nonempty list P of positive odd numbers, B(0^a 1 L,11 X(P)) has a finite live path to B(L,11 X(P')) where P' has positive odd entries and length |P|+1. Proof by strong induction on r=|P|, uniformly in a,L and the entries of P.

Write P=p::Q. The four-step B(00L) rule followed by B0 reaches C(1 0^(a-2)1L,111 X(P)); C consumes two ones, C1 consumes the third, reaching E(0001 0^(a-2)1L,X(P)); E0/D0 replaces the first separator with 11. The ten-step segment thus yields
    B(0001 0^(a-2)1 L,1^(p+2) X(Q)).
Next B00 and B0 (five steps total) give
    C(1 01 0^(a-2)1 L,1^(p+3) X(Q)).
Scan with m=p+2 gives
    B(01 Y(reverse(Q)) Y(p+2) 01 0^(a-2)1 L,11).
There are exactly r packets in the left list Y(reverse(Q)) Y(p+2). Pop the first, which has an even number of zeros, and obtain one odd right packet. Drain the remaining r-1 left packets in order using the induction hypothesis: at each call the current right list has size j with 1<=j<r. This yields B(01 0^(a-2)1 L,11 X(S)) with |S|=r and all entries odd. Finally pop (a-2)/2 pairs, yielding B(L,11 X((a-1)::S)). The proof works also for r=1, with no recursive calls. Every segment is finite and uses only specified transitions.

## Blank-start infinite family

The literal blank computation reaches A(empty,0011001) after exactly 17 steps, corresponding to P=[1]. For any nonempty positive odd list P, A(empty,0011 X(P)) takes two steps to C(11,11 X(P)). Scan with m=1 and L=1 gives
    B(01 Y(reverse(P)) Y(1) 1,11).
Pop the first of the r+1 packets. Apply Drain to the remaining r packets in order, obtaining B(1,11 X(P')) with |P'|=r+1 and odd entries. The final two-step B rule returns A(empty,0011 X(P')). The return has positive cost and never uses A1. Induction therefore gives arbitrarily long defined blank prefixes; no completion can halt.

This proof does not depend on guessing a closed form for individual packet lengths, and the recursion is well-founded by the number of right packets rather than tape width. It closes the mathematical obligation for this one literal only; integration into the generated child and other residual obligations remain separate.

## Kernel acceptance

Theorem `BB6.Agent32Raw30ZeroREOneRD90.never` in [Raw30ZeroREOneRD90.lean](Raw30ZeroREOneRD90.lean), source commit e35b8157299e9d4f87949c66c158625117a7d8f8, passed [run 47014839093](https://github.com/FlareZ123/bb6/actions/runs/47014839093). Axiom profile `[propext, Classical.choice, Quot.sound]`. Artifact 15675739280 SHA256 `76f3a869a03d9118b242d0c151d024cd5764bd309b9c5b198023b551672ce73b`. The first source attempt failed solely at explicit list-append normalization; the accepted revision uses the same recurrence. No global decrement claimed.
