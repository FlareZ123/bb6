# Direct two-zero exit: first new-history gate

**Status:** conditional mathematical continuation of the H023 arithmetic grammar. Eleven declarations in [SmallGatePhaseArithmetic.lean](SmallGatePhaseArithmetic.lean) were checked locally with Lean 4.36.0-rc2 (standard axioms only); the original-source chronological composition is not yet a checked theorem. This is not a blank-tape decision, a proof that a small exit occurs, or a Cover.

## Hypotheses and result

Use the reflected conventions of [AdmissibleFrontier.md](AdmissibleFrontier.md). Suppose a distinguished counter C(J) in the admissible phase takes a **direct** two-zero exit at an even reset level s≥2. Write N=3^(s+2), J=N-s-9, W for the right frontier before the drain, and F=2J+8-W. Assume W≥83, W=3 mod 4, and F≥0 (equivalently 2s+W+10≤2N). These bounds are appropriate to the post-seed regime; no claim is made for all small exits reached through nested gates.

Then the next three distinguished counters are
- J1=2N+22,
- J2=5N+s+29,
- J3=11N+7s+143 if the first subsequent large gate meets D in a newly produced odd block or A in its expansion; otherwise 2J3=13N+5s+115 if it meets C in that expansion or the following even block.

In all cases W3=2W+10s+43. In particular the first large gate after this small exit cannot query a pre-exit historical label, and cannot meet B. Neither the old historical atlas nor an assumption about the old grammar is needed for this finite continuation.

## Derivation

1. The source scalar drain at level s leaves the two-zero gate with k=N-3 pairs. The exact large-k small-gate identity of SmallGate.lean gives U(k+2,11) in 4k+403 primitive steps. Five ordinary zero rounds, the odd expansion and the even drain give C(J1), with W1=W+2s+15 and F1=4N-2s-W+37.

2. At C(J1), s+1 resets yield r=N-1 and residual j=N+s+26 odd. These values satisfy the exact stopping inequality j<2r. Set h=j/2. The odd-low counter gives O=U(4+3h,N-s-28) at left depth Ostart=F1+1. Its right frontier is WO=W+4s+17. Let P be the final alternating-pair count after its zero rounds. The odd block ends at Oend=5N-3s-W+9, with 2P+4=J2. Its five expansion first contacts are E,A,B,C,D at Oend+1,...,+5. The even block V starts at Vstart=Oend+5, has mV=J2+2 terminal ones and right frontier WV=W+4s+19. The even drain reaches C(J2) with F2=10N-2s-W+43 and W2=W+4s+23.

3. At C(J2), s+2 resets give j=2N+2s+34, r=3N-1, and an even half-residual. The next large gate has d=4N-2s-41, z=d+3, k=3N+3s+57 and WI=W+6s+27. The checked inequalities F1+5≤d<F2 force the target into the new blocks. Ostart=3 mod 4, Oend is odd and Vstart even; d=3 mod 4. Thus in O it is D at Ostart+2i+2 with odd remaining m; in the expansion only A or C can be hit (offset 2 or 4), and in V it is C at Vstart+2i+1 with even remaining m. B is excluded by parity. All interval endpoints and round guards are checked in the arithmetic module.

4. In the D branch the first contact is D with R=U(pc,m), pc+m=P+1. Transplanting the (01)^(k-1) suffix gives U(pc+k,m) by the existing D finish identity. Odd zero rounds and expansion followed by the even drain yield J3=J2+2k. At A, the right ray is 1^(2P+5); A1 goes to E with 1^(2P+6). Sweep k-1 alternating pairs into 1^(2P+2k+4), then the four-step E0 finish yields U(1,2P+2k+6). Its even drain gives the same J3.

5. In either C branch the first contact has R=0 U(pc,m) with pc+m=mV. For the expansion pc=0 and m=mV; for a V round pc=2+2i and m=6N+85-W. In both cases m is even and m≥k (checked, using the support inequality in the latter). The standard nine-step C marker transfer gives counter(j=k-3,p=pc+2,m). Let h=(k-4)/2, so j=2h+1. After h ordinary rounds and one odd-low round the left counter has been consumed and U(pc+2+3h+3,m-2h-2) remains, with even terminal length at least 2. This avoids any even-counter terminal-double or nested gate. Its even drain gives J3=J2+2+h. The exact formula 2J3=13N+5s+115 is checked.

6. The right frontier at the returned distinguished counter is WI+WO-1 in the D/A branch and WI+WV-3 in the C branch, both W3=2W+10s+43. The new F3=2J3+8-W3 is 3 mod 4 for D/A; for C it is 1 mod 4 if s=2 mod 4 and 3 mod 4 otherwise. W3=1 mod 4. The original admissible parity pair (F=1,W=3 mod 4) has not been restored. Do not equate F3=1 with re-entry into the previous grammar.

## Continuation and remaining proof work

[SmallGatePhaseNext.md](SmallGatePhaseNext.md) now analyzes the next scalar drains and a second large gate. In the C branch with s=2 mod 4 the original distinguished parity is restored; with s=4 mod 8 the second gate is confined to new blocks and its terminal-double obstruction has an arbitrary-tail source solution. The full chronological composition remains open.

The arithmetic is universal on the displayed domain and has no finite search bound. The source lemmas for historical A/C expansion contacts, A-marker completion and an even-terminal counter's odd-low completion should be combined with GuardedInternal and FastDrain to turn the above derivation into a guarded chronological source theorem. The chronology must use only actual first-contact certificates created during the segment. The new continuation narrows the subsequent phases; it does not yet exclude all later B contacts or resolve H023.

The arithmetic module was locally compiled from the text in this directory; its local SHA-256 is 9eccbe4fac1c2f545131c1cba3d2954c9ebcc5cf42a4bb5047a727174e2421d9. No source closure audit or exactness theorem is claimed for this addition.
