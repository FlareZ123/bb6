# OneREOneRD row 79: a closed language of unary run lists

Exact row 79 of [the frozen OneRD frontier](discovery-onere-47467721478/1RD.json):
`1RB0LE1RC0LF0RD1RE1LB---1RD0RA1RE1LF`, D1 missing.
[Raw30OneREOneRDR79.lean](Raw30OneREOneRDR79.lean) gives an all-time induction, not a finite simulation. Lean 4.36.0-rc2 locally checked the exact zipper proof core (copied run0/step0/join0 definitions; process/growth standard propext and Quot.sound). The original-source never bridge is prepared; acceptance is pending the existing manual CI gate. No child/global decrement yet.

Let X(m,L,R) be state A with nearest-first left word 10 1^m L and right R; Y similarly has 00 1^m L. Define a language of lists of positive run lengths S:
- empty and [1] are allowed;
- (k+3)::S is allowed for k>=0;
- 2::(b+1)::S is allowed for b>=0.
Each run is encoded as 0 followed by its ones. Define F on this language:
- F([])=[3,1], F([1])=[2,1];
- F((k+3)::S)=2::(k+1)::S;
- F(2::(b+1)::S)=(b+4)::F(S).

The root configuration A with left 001 and right 1^a enc(S) returns exactly to left 001 and right 1^(a+1) enc(F(S)), with cost 6a+15+P(S), where P([])=15, P([1])=11, P((k+3)::S)=13, P(2::(b+1)::S)=4+5(b+1)+P(S)+b+11. Authentic seed at step 22 is a=3,S=[1]. The language is closed by construction and the return cost positive, hence the hole D1 is never read for any compatible completion.

Proof mechanism: Y consumes each leading right one in 5 steps. An X with m=n+2 and left suffix 0 1^j L returns to X(j+1,L,1^n 01 R) in n+8 steps (four-step entry, n F1 moves, four-step finish). The same sweep at the blank left boundary gives X(1,[],1^n 01 R), then seven steps give Y(1,[],1 R'). For any encoded S and arbitrary left suffix L, Y(m,L,enc(S)) returns to X(m+1,L,res(S)), where enc(F(S))=01 res(S). The four clauses follow from 15- and 11-step terminal kernels, a four-step transfer plus 9-step X sweep for a big run, and a four-step bridge, unary right sweep, recursive call and X sweep for a pair. This is structural induction on the run grammar, with arbitrary untouched tails. The source proves the exact counted primitive returns and invokes the original SweepPumping nonhalting bridge.

This technique also explains why an uncorrelated run-length range or isolated forbidden-factor test can fail: a nonterminal length-one run can be safe when it is the second member of a pair, but not when inspected as the first member. The typed grammar tracks precisely that correlation.
