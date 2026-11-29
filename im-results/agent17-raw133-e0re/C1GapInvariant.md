# Exact nonhalting invariant for the Raw133 E0=0RE / E1=1LC growth leaf

**Claim (paper-level all-time proof):** every completion of the partial table `1RB0RF1RC0LB0RD1LA1LE1RD0RE1LC---1RA` is nonhalting from blank; F0 is never queried. This resolves the final mathematical growth obstruction of the 1LC six-hole child. Original-source Lean certification and the complete parent Cover are separate outstanding gates.

## Two run languages

At C1 write L (strictly left of head, near-to-far) and R (including head, near-to-far), omitting terminal blank zeros:

    L = 1^u 0 w
    R = 1^(2n+1) (0^g1 1^(2m1)) ... (0^gk 1^(2mk))

where u>=0, n>=1, w starts and ends in 1, gi,mi>=1. Put G=[g1,...,gk]. Define right gap languages P,Q, with O positive odd and E positive even:

    P = [] | O :: Q
    Q = [] | E :: Q | 1 :: P.

Define d(G) by decrementing the first gap, dropping it if it is 1, leaving [] empty. If G belongs to Q then d(G) belongs to P: even g becomes positive odd with Q suffix; g=1 exposes the P suffix.

For a finite left word w beginning and ending in 1, v is its first one-run length, and p(w) deletes that run and the following zero, then prepends 1. On an all-one word p(w)=1 (the following zero is blank). Define a type t(w) in {P,Q,X}, X inadmissible. For all-one 1^v the type is Q when v=1 or v even, P when v=3, X otherwise. For nonterminal w:

- v=1: Q iff t(1 p(w))=Q, X otherwise.
- v=2: t(p(w)).
- odd v>=3: Q if t(p(w))=P; P if v=3 and t(p(w))=Q; X otherwise.
- even v>=4: Q if t(p(w))=Q, X otherwise.

Both recursive arguments remove a zero; the all-one base obeys the same equations with p(w)=1. For v>=3 the rule precisely ensures that prepending gap v-2 to a list in t(w) yields a list in t(p(w)), whenever t(w) is valid.

**Invariant I:** the displayed C1 form holds, and either u=0 and G belongs to t(w) in {P,Q}, or u>0, t(L)=Q and G belongs to P.

## Exact primitive macro, all lengths

The literal transitions are A0=1RB, A1=0RF, B0=1RC, B1=0LB, C0=0RD, C1=1LA, D0=1LE, D1=1RD, E0=0RE, E1=1LC, F1=1RA. Factor the C1 return through C0 reached by B0. Let c be its head position, z its left stack, and the right side strictly beyond c start with j zeros followed by a ones (or blank).

**C0 phase.** C0 moves right into D; D scans ones and turns first zero into 1, moves left into E. When that preceding cell is the C0 zero, E0 moves right and E1 returns left to C0; otherwise E1 moves left to C. First fill of a zero immediately after c costs 4 and returns to C0; if next cell also zero, the second fill costs 4 and returns to C0. For a third zero the third fill costs 5 and returns C1 at c+1. Thus:
- j>=3: cost 13, new u'=0, head run 3+a if j=3, or head run 3 followed by gap j-3 and original a-run if j>3. With blank right, just 3.
- j=2,a>=1: after the two fills, D traverses a+2 ones, fills next zero and E1 returns to C1 two positions before that filled zero. Cost a+13, new left 1^a 0 z, head run 3, decrement/merge the gap following the a-run.
- j=0,a>=2: D traverses a ones, fills next zero, E1 returns C1. Cost a+3, new left 1^(a-2) 0 z, head run 3, same decrement/merge.
When a gap of length 1 is filled, the following even run 2m merges into head run 3+2m, and that gap disappears. On no next run, just head run 3. These are all cases under I. The D1 loop accounts for arbitrary sweep length; no F read occurs in this phase.

**A/B phase, u=0.** Write w=1^v followed by suffix. C1 moves left to A0, writes 1 and moves right to B1. B1 clears original head, the new 1 and v left ones; B0 writes 1 at first zero and moves right into C0. Cost v+5. Now z=p(w), j=v+1, a=2n, with original G after the run.

**A/B phase, u>0.** C1 moves left into A1; A1/F1 consumes two adjacent ones, writes 01, moves right by two and returns to A. Exactly n+1 pairs (including nearest left 1 and original head) before A0 at first zero beyond head run. A0 writes 1 and moves right to B. Since G is in P, first finite gap is odd.
- g=1, next run 2m: B1 clears three ones (first of next run, A0 write, last F1 write); B0 writes 1 at preceding A1 zero, enters C0. Cost 2n+8. Now z=11(01)^(n-1)0 1^(u-1)0w, j=2, a=2m-1.
- g>=3: B0 writes 1 at second zero, moves right into C0 at third. Cost 2n+5. Now z=111(01)^n 0 1^(u-1)0w, j=g-3, a=2m.
- No next run: same B0 and z, blank right.
Every F read is 1 in the n+1 pairs. The g=2 case would enter C1 immediately on an even run, but P excludes it.

## Preservation

For u=0:
- v=1: t(w)=Q and t(1p(w))=Q. C0 uses j=2,a=2n. New u'=2n>0, z=p(w), G'=d(G) in P. New left word 1^(2n)0z has even leading run and pop 1z of type Q, so its type is Q.
- v=2: j=3,a=2n, new u'=0, z=p(w), G'=G, head length 3+2n. t(w)=t(z).
- v>=3: j>3, new u'=0, z=p(w), G'=(v-2)::G, head length 3. Recursive type rule guarantees G' in t(z).

For u>0 put Y=1^u0w, t(Y)=Q, and Z_k=11(01)^(k-1)0 1^(u-1)0w (k>=1). The pop operation gives p(Z_1)=Y and p(Z_(k+1))=Z_k. Repeated v=2 reductions show t(Z_k)=Q. Words 1Z_k and 11Z_k have leading runs 3 and 4 with the same pop as Z_k; hence t(1Z_k)=P and t(11Z_k)=Q.
- g=1: z=Z_n. New u'=2m-1>0 odd, G'=d(Gtail) in P since Gtail is Q. Pop of new left word is 1z of type P. For u'>=3 odd this gives type Q; for u'=1 the special rule asks for t(11z)=Q, already shown.
- g=3: z=1Z_(n+1) of type P, t(1z)=Q. New u'=2m-2 even, G'=d(Gtail) in P. If u'=0, exactly the type of z; if positive, even leading run with pop 1z of type Q.
- g=5: same z, new u'=2m>0 even, same G' and type argument.
- g>=7 odd: same z, new u'=0, G'=(g-6)::Gtail in P (odd positive first gap and Q suffix), which is the type of z.
- Blank right: same z, new u'=0, G'=[] in P.

Every output head run is odd >=3, all later right runs are positive even, z begins/ends 1. Thus I is preserved after a positive finite number of defined transitions in every case.

## Blank-root conclusion and exact costs

The first 15 primitive transitions from blank reach C1, L=011, R=111 (u=0,w=11,n=1,G=[]). This satisfies I because t(11)=Q. Inductively concatenate the finite positive C1 returns to obtain arbitrarily long defined partial runs; no F0 query ever occurs, so every completion is nonhalting.

Macro costs are v+18+2n (v=1), v+18 (v>=2), 2n+21+(2m-1) (g=1), 2n+8+2m (g=3), 2n+18+2m (g=5), 2n+18 (g>=7 or blank). Local independent literal replay matched costs/configurations and preservation on 4,599 exhaustive short admissible pairs, 17,006 random admissible pairs selected from 300,000 proposals (seed 133), and 2,000 actual blank-root macros (43,809 primitive steps including entry). These finite tests check transcription; the all-time decision follows from the case proof above.

Next gate: original-source Lean formalization of the primitive sweeps and language invariant, then exact weighted leaf bridge plus Raw133LeftOdoRE in the complete 1LC Cover. No source-accepted kernel claim or global decrement yet.
