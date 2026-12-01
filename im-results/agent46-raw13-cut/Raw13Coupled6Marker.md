# Three B1-hole leaves: alternating-run / moving-marker invariant

Agent 46, 2026-12-01. Exact literal partial machines (D0 variants):
- `1RB1LD1RC---1LA1RE0RD0LA0RC1RF1LA0RD`
- `1RB1LD1RC---1LA1RE1LE0LA0RC1RF1LA0RD`
- `1RB1LD1RC---1LA1RE1RE0LA0RC1RF1LA0RD`

These were three unfilled entries of the Raw13 coupled6 E1=1RF sibling. The argument below proves nonhalting for every completion of B1 by exhibiting an indefinitely repeatable family of positive-time excursions, none reading B1. The finite tape rules and both marker-transfer cases have been checked locally in Lean 4.36.0-rc2 with the accepted SweepPumping/FastFAR source closure; the complete original-semantics Lean composition is in progress. Do not yet count these as accepted coverage.

## Notation and local moves

A(L,R) denotes state A with L the scanned cell and cells to its left (nearest first); R is right of the head, nearest first. Both words are zero-padded. Let P=01, W(r)=0 1^r, and T=011. The tape words in this note are exact, not run-length approximations.

All three machines share the following identities, with untouched tails X,Y:
- A(11 X,Y) -> A(X,P Y), in two steps.
- A(10 X,0 Y) -> A(X,011 Y), in 8 steps for D0=0RD, in 8 or 10 for 1LE (depending on the first bit of X), in 6 for 1RE. For a virtual blank use zero padding.
- A(0 X,00 Y) -> A(11 X,1 Y) in three steps.
- A(0 X,P^k W(4) Y) -> A(0 11 P^k 11 X,0 Y) in 2k+6.
- A(0 X,P^k W(2) 0 Y) -> A(11 P^k 11 X,1 Y) in 2k+5. Also works on the zero-padded right boundary, where the output right word is 1.
- Consequently A(0 X,T) -> A(X,P T) in nine steps (the last two-one scan then two pair pops).

For the two scan identities, A0,B0 consume the first 00; the next C is on a 1. Each C1,E0 traversal of another 01 pair prepends 01 behind the scanned 1 on L and transfers two cells from R. C1,E1,F1,D1 handle four consecutive ones, and C1,E1,F0 handle the two-one terminator. All finite transitions are determined by the displayed prefixes.

**Marker rule.** For every k>=0 and odd s>=1,
```
A(0 X, P^k W(3) W(s) 01 Y)
  -> A(0 11 P^k 11 X, P^((s+1)/2) 11 Y).
```
This includes arbitrary untouched X,Y. To derive it, use the same initial C scan, then C1,E1,F1 followed by D0. For 0RD, consume the next one and obtain A(00 11 P^k 11 X,0 1^(s-1) 01 Y). For 1LE/1RE and s>=3, obtain A(0 11 0 11 P^k 11 X,0 1^(s-3) 01 Y). For s=1 the latter variants directly reach A(11 0 11 P^k 11 X,11 Y). For the residual even run, repeat the four-one packet until it is 0 or 2; finish with fill-00 or the two-one packet, respectively. In all cases this reaches A(1^(s+1) 0 11 P^k 11 X,11 Y); pair pops give the claimed output. Every loop here is induction on a finite parameter, and no B1 is read.

## Exact right excursion

Encode a right word by its one-run vector (each entry includes the preceding zero), with final run 2 and zero-padded right end. Let
```
V = [1]^k0, b1, [1]^k1, b2, ..., bm, [1]^km, 2
bi = 4ji+1, ji>=1; k0>=1.
```
For m=0 use V=[1]^k,2 with k>=1.

A(0 X,V) first sweeps right: consume a long run 4j+1 with j four-one packets, leaving one residual singleton for the next scan. The resulting right-boundary A has R=1 and L with initial two ones, followed by zero-separated runs
```
[1]^km, bm, [1]^k(m-1), ..., b1, [1]^(k0-1), 3
```
and then the untouched X (no separator after the final 3). If m=0 this is simply [1]^(k-1),3. The formula follows by induction: j packets prepend 0 1^(4j-2) P^k 11 X, retaining the single residual 01; the next scan joins the last 1 of P with two ones and the 4j-2 ones into a 4j+1 run. The two-one terminal scan works at the implicit blank.

Pop the first pair and remove the next zero using the T rule. The right vector is now [1,2]. When a left odd run r=2a+1 and its following zero are consumed, a pair pops followed by the 10 rule give:
- r=1: increment the first right run by 2;
- r>=3: prepend [3] followed by (a-1) singleton runs.
Process all those left runs except the final 3, then pop one pair of that final run. Thus the exact excursion ends at A(1 X,V') where
```
m=0: V'=[1, 2k-1, 2]
m>0: V'=[1, 2k0+1, [1]^(2j1-1), 3+2k1,
         ... , [1]^(2j(m-1)-1), 3+2k(m-1),
         [1]^(2jm-1), 2km+1, 2].
```
For m=1 omit the intermediate terms. For all X this is a finite live excursion. If X=1^r Y with odd r, pop (r+1)/2 pairs, yielding A(Y,V') with that many additional leading singletons. Denote this operation G_r. If X is blank, the 10 rule instead increases the first singleton of V' to 3, returning to the left blank edge.

## Inductive root family

Let ODD be the vectors with m>=1, k0 positive odd, internal ki positive odd, terminal km even, and each bi=1 mod 4 >=5. Let EVEN have the same conditions except k0 positive even. Also use the temporary no-long class SINGLE(k)=[1]^k,2 for odd k>=1.

The exact excursion formula immediately proves:
- G_r, r=1 mod 4, maps EVEN to EVEN. Indeed the new leading gap is (r+3)/2 (positive even), the new long runs are 2k0+1 and 3+2ki and (if km>0) 2km+1, all 1 mod 4 and >=5. New internal gaps 2ji-1 are positive odd. If km=0, the last output singleton merges with the preceding singleton gap to give 2jm, even; otherwise the terminal gap is zero.
- For SINGLE(k), G_r gives [1]^((r+3)/2),2k-1,2; for k=1 and r=1 this is SINGLE(3), and for k>=3 odd with r=1 mod 4 it belongs to EVEN.
- G_7 maps EVEN or SINGLE(k>=3 odd) to ODD, since its leading gap is 5, with all other conditions unchanged.

From any blank-left A with vector in ODD, the exact right excursion and the final blank 10 rule return to blank-left A with
```
[3, 2k0+1] followed by a list of (1,s) pairs and terminal 2,
```
where each s is 1 mod 4, and there is at least one pair. This follows by partitioning each odd singleton gap followed by a long run into pairs (1,1) and (1,long). The last 2km+1 is either a long run preceded by an odd gap or a singleton completing an even gap. The leading 2k0+1 is 3 mod 4. 

Now the marker rule, first with k=0 and s=2k0+1, consumes the first singleton of the pair list. The left tail is 1111, and the next right prefix is P^k0 W(3). Apply the marker rule with the first s of the pair list: prepending 11 P^k0 11 to 1111 gives a left tail with leading run 2, followed by singleton runs and terminal left run 7. (k0>=1.) Each subsequent marker rule has even k=(s_previous-1)/2. It prepends 11 P^k 11; if k=0 it adds four to the leading even run, and otherwise it creates a leading two-one run, k-1 singleton runs, and a merged 1 mod 4 run before the previous rest. Therefore, after the last s in the pair list, the left tail is of the form
```
X = 1^(4a+2) 0 1^r1 0 ... 1^rℓ 0 1^7
```
with ri=1 mod 4, a>=0. Here the last marker consumes the first 1 of the terminal W(2), so right R=P^k W(4) for even k>=0. (The empty middle sequence of ri is allowed.)

Finish: the four-one packet, fill-00 using blank padding, and two pair pops reach A(P^k 11 X,P T).
- k=0: consume the leading 4a+4 ones of 11 X in pairs, yielding A at the next zero with right SINGLE(2a+3).
- k>0 even: L begins k-1 copies of 01 followed by 0 1^(4a+5) and the remaining left runs. Starting from SINGLE(1), the first G_1 gives SINGLE(3); the remaining G_1 and G_(4a+5) give EVEN (or enter EVEN from SINGLE(3)). 
- Consume all remaining left ri with G_ri, preserving EVEN (or entering it from SINGLE(k>=3)). Finally consume 0 1^7 with G_7, reaching blank-left A in ODD.

There is always a terminal run 7 on the left, and the first G operation before G_7 in the k>0 branch guarantees the required long run. Each complete ODD -> ODD return is strictly positive in time. Inductively the original computation has unbounded live prefixes.

## Seed and integration

Direct raw simulation from blank gives A([],01010101010111110101011) at steps 298, 314, 278 respectively (D0=0RD,1LE,1RE). The vector [1,1,1,1,1,5,1,1,2] is in ODD. These three literal certificates will close the 1RF sibling when joined to its other already-generated leaf proofs. The other seven missing literal tables in the full coupled6 roster remain independent obligations. No claim is made here that the coupled6 parent or the canonical BB6 upper bound has already been accepted.
