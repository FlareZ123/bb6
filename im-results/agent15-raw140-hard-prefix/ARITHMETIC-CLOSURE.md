# Raw140-37: arithmetic section closure, 2026-11-29 (Agent 15)

Status: research derivations and testable macro conjectures, **not** an unconditional Raw37 cover. The new D231 source is undergoing its exact-source gate. The arithmetic below avoids giant concrete tape or primitive-step replay. All ranks are six-phase ranks; do not confuse the F tail, D tail, and B tail types.

## Even-front invariant

Let S(p,n) denote `Raw14037ReturnFront.section2 p n` and suppose p+n is even, with the lower bounds required by the constituent macro theorems. The existing even front gives F(u,1,w,s;[2]) with
- w=2(p+n)+6;
- z=6u+rank(s)=n-8.

For F, let j=floor((z-1)/11), t=z-11j in 1..11. Its homogeneous drain gives v=1+9j and remaining 3 bank w-3j. Terminal G results are
```
t   consumed additional 3   added six   G suffix
1      4                   10        31
2      4                   10        31
3      3                    9        31
4      7                   17        31
5      0                    5        542
6      8                   18        31
7      8                   18        31
8      2                    9        55
9      2                    9        55
10     5                   15        31
11     8                   20        31
```
The resulting G(v+e,w-3j-1-r) uses the terminal G theorem (extra 1 in the left count from its terminal framing).

For every G31 row, b=vG+wG+4 is even. This follows because e-r is even and w is even. Thus only the existing even two-bank normalization is needed: H with a=2, k=2b, zD=wG-4. The H drain subtracts 11 from z, consumes 3 left sixes, adds 9 to a per round. In particular a+k is even. D terminal rows (c consumed sixes, d added fours):
```
t     c   d   suffix
1     3   6   62
2     6  11   62
3     5  10   62
4     5  10   62
5     4   9   62
6     8  15   62
7     1   5   215
8     9  18   62
9     9  18   62
10    3   9   231
11    3   9   231
```
For D62, a'+k' is odd, and dIter + dEndE + eEven give B(pB,zB)=(2(a'+k')+2,k'), hence pB even. D231 has a'+k' even. The new feedback below gives F with even w, so D231 is a recurrent branch, not an absorbing new grammar.

G55 has the existing G55Bridge, giving B(vG+wG+17,vG-6); its first coordinate is even.

For B(pB,zB), start subtracts 11 from rank and leaves K with p=7, k=pB-1. Drain j=floor((zB-12)/11), t=zB-11-11j. P=7+9j, K=pB-1-3j, so P+K even. Low B rows:
```
t   c  d  terminal
1   3  4  42
2   2  1  2222
3   4  7  42
4   4  7  42
5   4  -  B-exception
6   4  -  B-exception
7   4  7  215
8   4  9  42
9   6 11  215
10  6 11  215
11  5 10  215
```
For 215, S=(P+d,K-c-1). For 42, S=(P+d+3,K-c-4). In both cases the resulting sum is even (d-c-1 is even). Thus the ordinary front, G31/D62, G55 and clean B return all preserve the parity structure. The exceptional branches must be proved, not assumed covered.

## New D231 feedback

`Raw14037D231Return.lean` proves/attempts the uniform front
```
EL(2, 1^a (115)^(k+3) tail(s)) -> F(k,1,a+8,s;[2])
```
with primitive cost 33a+327+c+45k (c=the AR1 exit cost). This factors into two rounds and a 55 seed, then the established ER bank conversion. It uses only the common partial base plus AR1 whose output block is 6 and exit state DR. AR1 costs 5,9,3,7 for variants 37,40,44,83 respectively.

Composing D231.convert, exitOnes, collect and rotateSweep, a D231 with bank counts a',k' reaches F(w=a'+k'+12,z=a'-15). The relation on rank follows from the 6-tail counter starting at t542, advancing a'+2 times and one final carry/rotation, then removing three triplets. Verify this normalization using the existing rank/turn lemmas rather than deciding a huge turn value.

## New G542 normalization (derivation; source in preparation)

For G542(v,w), seed542 consumes 12 threes, then G-bank iterate uses j=floor((w-12)/2) pairs. The existing lastEven/lastOdd produces a BL empty-left bank with b=v+6+j+3+[w odd] and a=j+10-[w odd], right rank z=j+1:
- w even: BL([],2^b 5 4^a Bword(z)), b and a same parity;
- w odd: BL([],2^b 46 4^a Bword(z)), b and a opposite parity.

For w odd and b odd (a even), apply oddBank, then DR4 -> BL(6^(2b-1)4,56 4^a Bword). The generic bToB and bToD sweeps give E(2b+1,a,Bword), then eEven gives B(2b+2a+4,z). This branch occurs on the actual arithmetic orbit.

For w even, b even/a even: evenBank, convert1, CR5 and B sweeps give BR(5^(2b+2),4^a Bword). eTwo (requires a>=2), then sweepL gives E(2b+3,a-2,Bword), hence B(2b+2a+2,z). For w even, b odd/a odd: oddBank, finite framed DR(6X,54Y)->BL(X,546Y), bToB/bToD gives E(2b+1,a-1,Bword), same final formula B(2b+2a+2,z). The w odd/b even case is still open and must not be silently merged.

## New low-B exception normalization (derivation; source in preparation)

Rows t=5,6 have BL(3^(P+2) 5^(K-3),23 2^7 31). Write p=P+2,k=K-3. The first BL3->CR7->DR2->EL6->ER step enters the existing Raw14042Counter.counterCfg. Use counterIter for p-1 and one last scanTwo/scanTrip/prep/backAll; the finite finish uses marker7 then BL6 (not a following left 3). This gives BL(5^k,23 2^(p+7) Cword(p)).

BL5 -> DL(5^(k-1),22 3 2^(p+7) Cword); convert1, CR2, DR3, EL6 enter ER(2 6^(k+1)4,3 2^(p+7) Cword(p)). Reuse the entire C-counter scan and return once more. The BL(4,2^(p+k+10) Cword(p+1)) result sweeps into BR(5^(p+k+11),Cword(p+1)). BR3 consumes the first C-triplet head to yield DL(5^(p+k+11),222 Cword(p-5)). TwoBank.cycle consumes two 2s and adds four fives. DEntry.normalize37 then consumes the remaining 2 and the next triplet, giving H(a=2,k=p+k+17,z=p-11). Here p+k+17=P+K+16 is even. Small block-level traces corroborate the bank count. Requires p sufficiently large (two triplets).

## Predicted actual orbit after source-established second section

Arithmetic only; these are endpoints to derive with uniform source lemmas, not proof certificates:
```
S(1952,5714)
G55(4672,13781)
B(18470,4666)
B2222(P=3814,K=17200) -> D62(7040,39689)
B(93460,39689)
S(32477,82631)
G31(67610,207684)
D231(169922,493956)
F(w=663890,z=169907)
G31(139025,617547)
D62(505272,1344727)
B(3700000,1344727)
S(1100232,3333254)
S(15709022,46185508)
S(30917565,138675319)
G542(113461620,301365235)
B(829653726,150682612)
S(123285779,788558463)
D231(1316149436,4068906106)
S(8865126329,26939803299)
G542(22041657240,64262640183)
B(172608594862,32131320086)
S(26289261892,163845507562)
S(693619047185,2013444987283)
B(31356763203072,11697921567084)
B-exception(t=5,P=9571026736699,K=28166420957507)
D62(7830840057299,35127167675122)
B(85916015464844,35127167675122)
B-exception(t=6,P=28740409916002,K=76335878826178)
D62(23514880840370,97237995128737)
S(79558359650789,214986298721283)
D231(434010018943766,1268039134869672)
G55(355099106408527,1583682785010608)
B(1938781891419152,355099106408521)
B2222(P=290535632516059,K=1841936680580467) [odd left depletion]
```
The last B2222 cannot use the existing evenBanks bridge: K is odd. Need pair iterate then first half-pair, followed by a dedicated odd-left depletion. D215 and the fourth G542 parity case remain to close.

Do not promote these orbit forecasts to a cover or an upper-bound proof. The structural target is a finite family of arithmetic return maps on a growing cone, with all branch residue cases covered and source-accepted.
