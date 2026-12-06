# Raw30 1RE/1RD row 59: four-phase unbounded return

Exact partial table: `1RB---1RC0LE0RD1RE1LB1RA1RD0LF1RE1LE`.
The hole is A1. The following counted return construction is an all-time paper proof for this literal; the original-semantics Lean bridge and whole-child Cover are not yet checked. The complete phase composition, seed and positive-cost iteration have passed Lean 4.36.0-rc2 with copied exact zipper definitions. See [the source module](Raw30OneREOneRDR59.lean). The source bridge uses the repository's existing never_of_growth theorem; the original-semantics CI run [47637835046](https://github.com/FlareZ123/bb6/actions/runs/47637835046) succeeded.

## Section language

Use nearest-first zipper lists, with L including the scanned square. Write A(L,R) for state A. Set T(n)=0 1^n, H=01, J=10, S=0001, V_m=00 1^m, U_m=0000 1^m. All sections have L=T(2). Define four phases:

| Phase | R | Conditions |
|---|---|---|
| I(a,b,c,m) | 1 H^a S H^b S H^c V_m | a=0 mod 4, b=3 mod 4, c positive odd, m>=1 |
| II(a,b,c,m) | same | a=3 mod 4, b=1 mod 4, c positive odd, m>=1 |
| III(a,d,m) | 1 H^a S H^d U_m | a=0 mod 4, d=3 mod 4, m>=1 |
| IV(a,d,m) | same | a=3 mod 4, d=1 mod 4, m>=1 |

Blank start reaches I(0,3,7,2) after 506 primitive moves, by direct exact zipper replay. The counted returns are:

* I -> II(a+3,b-2,c,m), 30+7a moves.
* II, c>=3 -> I(a+1,b+2,c-2,m), 44+7(a+b) moves.
* II, c=1 -> III(a+1,b+2,m), same clock.
* III -> IV(a+3,d-2,m), 30+7a moves.
* IV -> I(0,a,d,m+1), 51+7(a+d) moves.

Each phase preserves the next phase's domain and every clock is positive. Each constituent transition is defined in the exact partial table, so no return traverses A1. Induction on the number of returns proves arbitrary-length live prefixes under every completion of A1; in particular this is a nonhalting literal, not a bounded simulation conclusion.

## Primitive identities and composition

The three-step A(0L,1R) -> F(L,00R) is followed by two-step F/E sweeps consuming 11 on the left and prepending H on the right. Induction gives the following general counted returns with a zero-headed or blank L:

* A(T(2k+1)L,1R) -> A(T(2)L.tail,J^k 0R), 6+2k.
* A(T(2k+2)L,1R) -> A(T(3)L.tail,J^k 0R), 8+2k.
* A(0L,0010R) -> A(01011L,R), 4.
* A(0L,000010R) -> A(0 1^6 L,R), 8.
* A(0L,0HH R) -> A(0 1^4 L,0R), 10.
* A(T(2k+1)L,000001R) -> A(T(3)L.tail,J^(k+1) 011R), 17+2k.

The last identity starts with the ten-step A(0L,000001R) -> F(111L,0011R), then the same scan. Repeating the pair identity consumes 2k H in 10k moves and extends the unary left run by 4k. Word rotations follow by induction, including J^(n+1)0 H^(j+1)R=1 H^n S H^j R, J^(n+1)0 V_m=1 H^n U_m, and J^(n+1)0 1^m=1 H^n V_m.

For an even first strip a and second strip b>=2, the successive states (all A) and clocks are:
1. A(T(3),0 H^a S H^b R), 8.
2. A(T(3+2a),0 S H^b R), 5a.
3. A(T(9+2a),1 H^(b-1) R), 8.
4. A(T(2),1 H^(a+3) S H^(b-2) R), 14+2a.
This proves I and III.

For odd a,b, the prefix of II and IV consists of:
1. A(T(3),0 H^a S H^b R), 8.
2. A(T(2a+1),0 H S H^b R), 5(a-1).
3. A(T(1)T(2a+3),001 H^b R), 4.
4. A(T(1)T(3)T(2a+3),1 H^(b-1)R), 4.
5. A(T(5)T(2a+3),0 H^(b-1)R), 6.
6. A(T(2b+3)T(2a+3),0R), 5(b-1).
Clock 12+5a+5b.

For II put R=S H^c V_m. Apply the right-four identity (8) to obtain A(T(2b+9)T(2a+3),1 H^(c-1)V_m), then the odd return with index b+4 (14+2b), obtaining A(T(2a+5),J^(b+4)0 H^(c-1)V_m). Rotate; if c>=3 this right word is 1 H^(b+3)S H^(c-2)V_m, and if c=1 it is 1 H^(b+3)U_m. The odd return with index a+2 (10+2a) gives the claimed next phase after rotation.

For IV put R=U_m and use the same odd prefix with b=d. Apply terminal-five with index d+1 (19+2d) to get A(T(2a+6),J^(d+2)0 1^(m+1)). Rotate to 1 H^(d+1)V_(m+1). The even return with index a+2 (12+2a) gives A(T(3),1 H^(a+1)S H^d V_(m+1)); the odd return with index 1 (8) gives the stated I(0,a,d,m+1).

The result addresses precisely row 59 of discovery-onere-47467721478/1RD.json. No other literal, parent Cover, or global Canonical37 decrement is claimed.

## Source acceptance and next integration

The six original-source hard theorems all passed: rows 41 (47525996104), 49 (47590068988), 58 (47525093042), 59 (47637835046), 79 (47589090154), 91 (47590065133). The exact saved 93-row hard frontier has 75 block candidates, including one two-hole literal, and 12 finite single-hole queries, largest 3702. The existing parallel child pipeline now has a OneREOneRD selector at bound 20000, using exact frozen manifest equality before original-source compilation. Full child and parent acceptance are still pending.
