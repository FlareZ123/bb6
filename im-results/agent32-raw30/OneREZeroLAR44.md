# Row 44: all-time unary-run list recurrence

**Status:** exact mathematical nonhalting proof, original-source Lean check pending. Table `1RB0RF1RC1LE0RD1RE1LB---0LA0RA1LD0LF`; D1 is the only hole. This replaces the earlier open-status macro reduction (preserved in [OneREZeroLAR44MacroHistory.md](OneREZeroLAR44MacroHistory.md)). All four recurrence cases are consequences of the exact prefix identities in Row44MacroClosure.js, not extrapolated simulations.

## Configuration and invariant

Write F(L,R), A(L,R) for the corresponding states with nearest-first left tape **00L** (includes the scanned cell) and right tape R, each padded by infinitely many zeros. Let A[a1,...,ak;b] denote A(1^a1 0 ... 1^ak 0 1^b, empty). b is 6 or 19. Let T_b be [19] for b=6 and [20,6] for b=19; this notation includes the new terminal. All nonterminal runs are positive even.

At each epoch the prefix is either [a] (a even >=4) or [2,a] (a even >=2), followed by a list L of big runs (even >=8), then b. From the authentic blank orbit, step **18074** reaches A[2,34,20,20,20,20,20;6]. The following four identities hold whenever there are enough big runs in the tail (at least three suffice):

    [a, L, b]       -> [2,a-4,L,T_b]       (a>=6)
    [4,c,L,b]       -> [2,c+2,L,T_b]
    [2,a,c,L,b]     -> [a,c+2,L,T_b]       (a>=4)
    [2,2,c,d,L,b]   -> [2,c-4,d+6,L,T_b].

Here commas between lists mean concatenation. Each arrow is a positive finite sequence of defined primitive moves, no D1. The proof below supplies the exact macro paths; cost not needed for nonhalting.

Call cases two and four exceptional. A regular case does not reduce the count of big runs L, and an exceptional one reduces it by exactly one before the optional append of 20. The new prefix following either exceptional case is [2,a] with a>=4, so the very next epoch is regular. In every pair of epochs, at most one exception occurs and exactly one terminal-19 epoch appends a big run 20. Starting with b=6 and five big runs, the count at each even epoch is >=5, and at each intervening odd epoch >=4. Thus all required big runs exist, all four identities can be applied indefinitely, and D1 is never read. This proves nonhalting for every completion of the table.

## Exact transfer calculus

Number prefix rules from 0 as in Row44MacroClosure.js. Every rule has arbitrary opaque suffixes. Let P=01, Q=10, O=11, and B_j=P^j111. The following are the only rules used:

- F(11X,Y) -> F(X,01Y) (rule 0, cost 6); repeat k times to remove O^k and prepend P^k.
- F(101X,Y) -> F(X,111Y) (1,5).
- F(100X,0Y) -> F(0111X,Y) (2,9).
- F(0X,10Y) -> F(011X,Y) (4,6); repeat k times to consume Q^k and insert O^k after the leading zero.
- F(0X,11Y) -> F(11X,0Y) (5,7).
- F(0X,0Y) -> A(11X,Y) (6,5).
- A(X,10Y) -> F(00X,Y) (7,4).
- A(X,11Y) -> F(0X,0Y) (8,5).
- A(X,010Y) -> F(110X,Y) (9,5).
- A(X,0000Y) -> F(1110X,Y) (13,8).

For zero-padded tape words, terminal zero padding can always be supplied explicitly.

**Even pair transfer.** For n>=0, arbitrary X,Y,

    F(0 O^n 0X,11Y) -> F(O^(n+1)0X,0Y)
      -> F(0X,P^(n+1)0Y) -> A(11X,1 P^n 0Y)
      -> F(00 11X,Q^n Y) -> F(0 O^n 0 11X,Y).

The first step uses 5, then rule 0 n+1 times, 6, 7, and 4 n times (the rotation 1 P^n 0 = Q^(n+1)). Cost 12n+22. This also covers n=0 (two leading zeros).

**Odd terminal transfer.** For n>=0,

    F(0 1^(2n+1),11Y) -> F(1^(2n+3),0Y)
      -> F(1,P^(n+1)0Y) -> F(0111,Q^(n+1)Y)
      -> F(0 1^(2n+5),Y).

Use rules 5, 0 n+1 times, 2 with left padding, 4 n+1 times. Cost 12n+28. Each pair of right ones increases the odd terminal left run by 4, not 2.

**Ordinary packet.** For j>=2, any W,Y,

    F(0W,B_j Y) -> F(00 11W,1 P^(j-2)111 Y)
      -> F(0 O^(j-2) 0 11W,1111Y)
      -> F(0 O^(j-2) 0 1^6 W,Y).

Use 6+7, rule 4 j-2 times, then two even pair transfers. Thus an input packet corresponding to original even run a=2(j+1) creates a new head of length a-6 (possibly 0) and increments the previous head by 6. This is the entire right decoder for big runs.

**End P.** With blank right padding, F(0W,P) -> A(11 0 11W,empty), using 6,7,6. In particular this produces [2,n+2,...] when W starts with n ones (n=0 allowed).

## Left scan and terminal reset

From A[a1,...,ak;b], use 13 with blank padding, then rule 0 once, then 1 to enter the first even run. Each even nonterminal a_i=2(j_i+1) is entered with a_i-1 ones; pop j_i pairs by 0, then use 1 to enter the next run. Immediately upon entering the terminal b, the right word is 111 Q' where Q'=B_(j_k)...B_(j_1)P. Left has b-1 ones. This follows by induction: each crossing inserts 111, and each left pair inserts P.

- If b=6, use rule 0 twice and rule 2 at the terminal singleton: F(0111,1 P 111 Q'). Rule 4 once leaves F(0 1^5,1111 Q'). Two odd-terminal transfers give F(0 1^13,Q').
- If b=19, use rule 0 nine times, 6 and 7: F(00 11,1 P^7 111 Q'). Rule 4 seven times and two even pair transfers give F(0 1^14 0 1^6,Q').

Now consume the packets for the big tail runs, last-to-first, by the ordinary packet identity. The very first packet increments 13 to 19, or 14 to 20 with terminal 6. Each subsequent packet restores the previous big run from its temporary a-6 to a. Consequently, before processing the prefix packets, the left word is of the form 0W: W has first run c-6, where c is the first big run of the input L, followed by its remaining big runs, then T_b. There is at least one big packet, and c>=8, so W begins with a positive even run. All suffixes are arbitrary and preserved.

## Four final decoders

1. **Prefix [a>=6].** Remaining right B_(a/2-1) P. Ordinary packet gives F(0 1^(a-6) 0 1^6 W,P). End P gives A(11 0 1^(a-4) 0 1^6 W,empty). Hence [2,a-4,L,T_b]. Works even a=6 (zero temporary head).
2. **Prefix [4].** Remaining right B_1 P = 0 1^4 P. Two repetitions of 6+8 give F(0 1^4 W,001). Then 6 gives A(1^6 W,01); rule 9 with padding gives F(110 1^6 W,empty); rule 0 gives F(0 1^6 W,P). End P yields A(11 0 1^8 W,empty). This restores c-6 to c+2, and produces [2,c+2,rest L,T_b].
3. **Prefix [2,a>=4].** Remaining right B_j 111 P, j=a/2-1. If j>=2, ordinary packet's initial 6+7 and j-2 rule-4 operations give F(0 O^(j-2) 0 11W,1^7 P). Three even pair transfers leave right 101 and second left head 1^8W. Two applications of 4 (last padded), then 6 with blank padding, give A(1^a 0 1^8 W,empty). If a=4 (j=1), use 6+8 three times on 0 1^7 P, giving F(0 1^6 W,01P). Then 6+7, 4 with padding, 6 with padding give A(1111 0 1^8 W,empty), the same formula.
4. **Prefix [2,2].** Here consume the first big c packet together with both B_0 packets rather than in the ordinary tail loop. Before that, W starts with d-6, where d is the second big run. The remaining right B_j 111111 P, j=c/2-1>=3. Its initial 6+7 and j-2 rule-4 operations leave ten right ones, and left 0 O^(j-2) 0 11W. Five even pair transfers yield F(0 1^(c-6) 0 1^12 W,P); End P yields A(11 0 1^(c-4) 0 1^12 W,empty), i.e. [2,c-4,d+6,rest L,T_b].

This establishes every recurrence on the entire indicated family. All transfer rules are actual primitive identities (including their padded boundary cases); no finite abstract-state closure assumption is used.

## Reproduction

[OneREZeroLAR44Returns.py](OneREZeroLAR44Returns.py) independently checks the authentic 18074-step seed and 150 randomized return identities by exact primitive replay, with fixed random seed 44. This test is secondary to the above symbolic proof. Formal source integration remains the next task.


**Original-source acceptance:** [47509302189](https://github.com/FlareZ123/bb6/actions/runs/47509302189), source 80ad368aed772ee02ad2f0511bcdaba724e04865, SUCCESS. The exact source theorem `BB6.Agent32Raw30OneREZeroLAR44.never` is accepted with only standard axioms. The full 0LA Cover is a separate proof obligation.
