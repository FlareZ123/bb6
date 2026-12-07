# Continuing the direct small-gate excursion

**Scope:** conditional H023 arithmetic and exact source-macro progress, not a proof of blank nonhalting or a claim that the small exit occurs. Retain all assumptions of [SmallGatePhase.md](SmallGatePhase.md), including N=3^(s+2), even s>=2, W=3 mod 4, W>=83 and 2s+W+10<=2N. The stronger numerical hypotheses N=1 mod 8 and N>=3s+75 follow from these. The first three distinguished returns remain as in that document.

## Fourth return, and restoration in one residue class

Let J3D=11N+7s+143 and J3C=(13N+5s+115)/2, W3=2W+10s+43. Apply the scalar reset formula of CounterReturn.md. In the D/A branch the next reset level is s+3, with odd residual 2N+8s+149. Therefore J4D=38N+8s+152, W4D=2W+12s+55. There is no intervening history query.

In the C branch the next reset level is still s+2, and its residual is (7N+7s+125)/2. Its exact classification is:

| s mod 8 | fourth return or next gate |
|---|---|
| 2 or 6 | J4=(31N+7s+131)/2, W4=2W+12s+53; original distinguished parity restored |
| 0 | J4=(31N+7s+129)/4, W4=2W+12s+51; safe odd-half branch |
| 4 | second large history query, handled below |

The restored class has even J4, F4=1 mod 4 and W4=3 mod 4. This alone does not validate all excursion-era history labels. The following drain is again safe odd-low at level s+3, giving J5=(85N+9s+149)/2, W5=2W+14s+65. At s=2 mod 8, the next gate, at level s+4, has depth (77N-11s-177)/2. It lies strictly in the fresh odd block between the fourth and fifth counters, hence is C with odd terminal length. It cannot consult an excursion-era label. At s=6 mod 8 the next scalar drain is safe odd-half instead.

## Second large gate in the s=4 mod 8 branch

The new depth and alternating count are

  2d=5N-7s-139,
  4k=21N+21s+399.

Write F0=2N-2s-W-10 and V0=F0+25. The first even block after the small exit starts at V0 with U(1,2N+24) and ends at F1=4N+37-2s-W. The next odd block starts at O1=F1+1 with terminal count N-s-28. The inequalities V0<d<=O1+(N-s-29) put the second query entirely inside these two new blocks. Here d=3 mod 4, V0=2 mod 4, O1=3 mod 4.

If d>F1, it is a D contact in the odd block (possibly its initial root), with pc+m=(J2+2)/2, m positive odd. The standard D transfer and odd drain give J4=J2+2k, where J2=5N+s+29.

If d<=F1, then d=V0+2i+1, the contact is C with right ray 0 U(pc,m), pc=2+2i, m=2N+24-2i-2. We have m positive, m=0 mod 4, and m<k. Unlike the preceding gate, the C-counter does **not** have enough terminal ones to consume the left alternating block. After the nine-step C transfer to C(k-3,pc+2,m) and (m-2)/2 ordinary rounds, we reach exactly C(j',p',2), where

  j'=k-m-1 is positive odd,
  p'=2N+23+m/2 is positive odd.

This was the new terminal-double obstruction. Its source solution is in [EvenCounterDouble.lean](EvenCounterDouble.lean). A terminal-double entry with positive p' and arbitrary left tail v takes 2p'+25 moves and produces D((10)^(p'-1) 1 v,0,U(1,5)). For v=(10)^j'1, the tail beyond this alternating prefix is 11(01)^j'. The arbitrary-tail odd-counter reset theorem uses level s+1, residual a=p'-N+s+3. Indeed the earlier C hit implies N+50<W+s, and the contact mass satisfies 2m+2W=3N+3s+215. These force a odd and 0<=a<2(N-1). The prefix ends with two leading zeros on the right, with P=2+3 floor(a/2), M=2(N-1)-2 floor(a/2)-1 positive odd. The remaining double-one marker finishes safely in 4j'+12 moves, reaching U(P+j'+3,M). Odd drain gives exactly

  J4=J2+2k-3m/2.

Both second-gate branches give W4=3W+16s+63 (right support update from the replay translation and the indicated resets). In the V/C branch the double entry adds four, the s+1 resets add 2(s+1), the final odd drain adds six; the replay translation adds the incoming gate support minus seven. In the O/D branch the replay and final drain give the same total. This new phase has W4=0 mod 4, not the original parity. No B hit occurs at the second query.

## Proof status and open obligations

[SmallGatePhaseNext.lean](SmallGatePhaseNext.lean) (ten audited declarations) and [SmallGateSecond.lean](SmallGateSecond.lean) (four audited declarations) compile under local Lean 4.36.0-rc2 with only standard axioms. The arbitrary-tail terminal-double theorem and four other audited source-macro statements compile against the exact relevant original H023 source slices (H023, Double, ArbitraryTail and CounterTail) with propext and Quot.sound. This is not yet a full remote dependency-closure audit. [GuardEvenDouble.lean](GuardEvenDouble.lean) adds the guarded arbitrary-tail double/padded path and the chronological even-counter-to-root return, with six audited declarations locally compiling against exact relevant guarded-source slices (propext and Quot.sound only). The source theorem At.even_counter_padded_return keeps the prior frontier unchanged until the final two-cell extension. The complete chronological composition from the direct small exit through these returns is still pending. In particular prove the first-contact certificate for the initial O1 root if d=O1, and connect the arithmetic branch to these guarded returns. The remaining branches beyond these returns and possible consultations of malformed historical labels are open.
