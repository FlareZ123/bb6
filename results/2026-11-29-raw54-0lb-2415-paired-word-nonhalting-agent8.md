# Raw54 E1=0LB residual 2415: exact paired-word sweep recurrence

**Original-source Lean theorem, locally kernel-accepted (Lean 4.36.0-rc2).** Every completion of one-hole table `1RB0LA_1RC0LB_0RD0RE_1LD0LE_1RF0LB_0RA---` runs forever from blank. Census index 2415, mass 25. This is one of the two remaining individual 0LB residuals, not a full child or global Cover.

Words are left-to-right; brackets denote scanned bit/state. All cells left of the initial 1 are blank. Let U be the eventually-zero infinite binary words whose maximal runs of ones have even length (tokens 0 and 11 followed by infinite zeros). Define
* I(k,u) = 1[F0](1100)^k 11110000 u;
* II(k,u) = 1[F0](1100)^k 001111 u,
for k≥0, u∈U. Blank reaches I(0,0^ω) in exactly 13 defined steps, head -1, ones at -2,0,1,2,3.

## Finite local equalities

Each row gives input word, zero-based head, state, steps, output word, head, state. Every read/write is inside the displayed word; final head -1 means entering the unchanged left context. These equalities therefore hold in arbitrary surrounding contexts. The checker below verifies every row and the blank entry.

| Input | h | q | steps | Output | h' | q' |
|---|---:|---|---:|---|---:|---|
| 01100 | 0 | F | 6 | 11010 | 4 | F |
| 011110000 | 0 | F | 27 | 000001111 | -1 | B |
| 0001111 | 0 | F | 9 | 0111101 | 5 | F |
| 01011 | 0 | F | 7 | 11101 | 3 | F |
| 011111 | 0 | F | 10 | 111101 | 4 | F |
| 0100 | 0 | F | 9 | 0011 | -1 | B |
| 01110 | 0 | F | 12 | 10011 | 0 | B |
| 1000 | 1 | B | 6 | 0011 | -1 | B |
| 0000 | 1 | B | 6 | 1011 | 1 | F |
| 1 | 0 | B | 1 | 0 | -1 | B |
| 0010 | 2 | B | 7 | 1011 | 1 | F |

The first rule transfers [F0]1100 → 1101[F0]. Transfer k blocks in 6k steps, yielding left prefix 1(1101)^k.

## Two restoration lemmas

1. B scanning the last 1 of left prefix 1(1101)^k, followed by 0R, reaches 1[F0](1100)^k11R in 8k+7 steps. For k>0 write the prefix L1101. Clear the last 1 (B1), apply the 1000 rule at the third bit, then clear the first 1. This costs 8 steps and lands on the final 1 of L with right context 0(0011)R. Repeat k times; the 0010 rule handles the sole initial 1, using two blank cells on its left. Use 11(0011)^k=(1100)^k11.

2. 1(1101)^k[B0]00R reaches 1[F0](1100)^k1111R in 8k+12 steps. For k=0 apply 1000 then 0000, with the blank left tail. For k>0 apply 1000 once, putting B at the third bit of the last 1101 with right context 0011R. Apply 1000 once more and clear the first 1. The head is now B on the last 1 of the preceding prefix, with right context 0(0011)11R. Apply lemma 1 at k-1; cost 6+6+1+8(k-1)+7=8k+12.

## I → II

Transfer k blocks, then apply the 27-step rule to [F0]11110000. It lands on the final 1 of the transferred prefix with right context 000001111u. Lemma 1 with R=00001111u yields
1[F0](1100)^k1100001111u = II(k+1,u).
Cost 6k+27+8k+7=14k+34.

## II → I

Transfer k blocks, then apply the 9-step rule to [F0]001111, giving
1(1101)^k 0 1111 [F0]1u.

There are four exhaustive alternatives for u∈U:
* u=011w: rule 01011 produces 111[F0]1w, consuming three bits.
* u=1111w: rule 011111 produces 1111[F0]1w, consuming four bits.
* u=00w: rule 0100 puts B on the preceding 1 with right context 0011w.
* u=110w: rule 01110 puts B on a new 1 with right context 0011w.

Every w remains in U; all removed ones occur in pairs. The carry must terminate since each carry removes at least two ones and u has finitely many. Let a and b count the three- and four-bit carries and c=3a+4b. At the 00 terminal case B clears 4+c ones, reaching the distinguished zero with right context 0^(6+c)11w. At the 110 case B clears 5+c ones, reaching the same zero with right context 0^(7+c)11w. Apply lemma 2. Output I(k,v) with v=0^c11w or 0^(c+1)11w respectively, again in U. Exact costs are 14k+34+10a+14b or 14k+38+10a+14b respectively.

These positive finite recurrences alternate forever and increase k on every I→II. Every local transition is defined and none queries F1. Hence all completions, including a halting F1 assignment, have identical infinite blank runs. This implies a Cover at every weighted bound after connection to the original semantics.

## Reproducible local checker

```python
rows = [
("01100",0,"F",6,"11010",4,"F"),
("011110000",0,"F",27,"000001111",-1,"B"),
("0001111",0,"F",9,"0111101",5,"F"),
("01011",0,"F",7,"11101",3,"F"),
("011111",0,"F",10,"111101",4,"F"),
("0100",0,"F",9,"0011",-1,"B"),
("01110",0,"F",12,"10011",0,"B"),
("1000",1,"B",6,"0011",-1,"B"),
("0000",1,"B",6,"1011",1,"F"),
("1",0,"B",1,"0",-1,"B"),
("0010",2,"B",7,"1011",1,"F"),
]
table = "1RB0LA_1RC0LB_0RD0RE_1LD0LE_1RF0LB_0RA---"
M = {(q,str(a)): p[3*a:3*a+3]
     for q,p in zip("ABCDEF",table.split("_")) for a in (0,1)}
for x,h,q,n,y,g,r in rows:
    tape=list(x)
    for _ in range(n):
        assert 0<=h<len(tape)
        mv=M[q,tape[h]]
        assert mv!="---"
        tape[h]=mv[0]
        h+=1 if mv[1]=="R" else -1
        q=mv[2]
    assert ("".join(tape),h,q)==(y,g,r)
tape={}; h=0; q="A"
for _ in range(13):
    mv=M[q,tape.get(h,"0")]
    assert mv!="---"
    tape[h]=mv[0]
    h+=1 if mv[1]=="R" else -1
    q=mv[2]
assert (q,h,sorted(i for i,b in tape.items() if b=="1"))==("F",-1,[-2,0,1,2,3])
print("11 local equalities and blank entry accepted")
```

All eleven equalities and blank entry evaluated in Python on 29 November 2026. The unbounded proof is the carry/restore induction above, not extrapolation from bounded simulation. The original-source Lean proof is [Raw54LB2415.lean](../im-results/agent8-raw54/Raw54LB2415.lean), commit `83a40acdc4975b7ef0c57c5f6bd9327e2915768a`. It compiled locally against dependency closure artifact 15298016818 (SHA-256 `cd1a0d6072a0895223e155382c3725e09b17c9cc00fecff9c0fccc3d596c607f`). `I_to_II`, `carry_done`, and `never` depend only on `propext, Quot.sound`; `cover` only on `propext, Classical.choice, Quot.sound`. The Lean blank entry uses the 47-step II(1,[]) configuration to avoid implicit trailing-zero padding. Exact-roster equality, remote CI and ledger consumption are still pending. Residual 2273 remains unresolved.
