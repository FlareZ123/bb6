# H081 blank-left renewals and a genuine counterexample to unrestricted renewal

**Status:** exact run-stack derivations, finite executable prefix certificate, and independent primitive simulations. The proposed universal blank-left renewal is false. There is a proven parametric family of *synthetic* configurations that reaches C1; no member is claimed reachable from the authentic blank input. A narrower positive result is that every blank-left section with one or two right runs satisfying RightGood has a safe finite return to a blank-left phase-one section, possibly of larger depth. Neither result decides the original machine.

## 1. General right separators

Represent a B0 section by L,g,R,D, where L is the usual left digit list, g is the number of leading zeros on the right, R is the positive run list, and D contains the positive lengths of the separators between successive right runs. For R empty set g=0, D empty. When R is nonempty and g=0, the next primitive transition is B0→C1 (defined), then the partial machine has no transition. For other sections all macros below are sound directly from the bit-level arbitrary-tail equations in H081Macro.lean. They generalize the usual model without postulating any gap invariant.

- Reset g>=3: consume exactly the first three right zeros. When g=3, boost the first run by 3. When g>3, prepend a run of length 3 separated from the old first run by g-3 zeros. For blank right use the new singleton 3. Delete the first two left digits a,b (implicit zero padding). If a>0 prepend run a with separator 1 and set new g=b+1, otherwise set g=b+2. Cost 8+a+b.
- Transfer g=2: consume first run n, replace leading left digit a by a+n, set g=d+2 where d is the separator to the next run (or zero for blank right). Cost 5n.
- Even sweep g=1,n=2k+2: prepend 00,1^k,a+1 before the old left tail; consume first run, g becomes its separator d (zero if blank). Cost 6k+5.
- Odd sweep g=1,n=2k+1: if d=1 and another run m exists, consume n and m, new left m-1,1^k,a+1,T, g=d_next+2 (zero if blank), cost 6k+6+5(m-1). If d>=2 or no next run, consume n and two zeros, new left 1,0,1^k,a+1,T, g=d-2 (zero if blank), cost 6k+4. In particular d=2 with a next run produces the *genuine* B0→C1 obstruction.

All separators below are 1 unless stated. These equations use implicit trailing blank cells, exactly as LiveAt modulo padding in H081Padding.lean. A gap beyond 4 is not itself a halt.

## 2. Odd-first universal return

For an arbitrary right tail R and blank left, start phase 1 with [2k+1,m]++R, m>=3. One odd inner sweep gives reset left (m-1),1^(k+1), right R, with blank-right interpreted as reset. Define j=k+1, q=floor(j/2), e=j mod 2. Perform q paired resets across the unary block, and when e=1 perform one more pair with third digit zero (it uses implicit padding). The positive leading digit becomes A=m-1+q. The final reset of [A,0] gives blank left at phase one with right

    [A, r+3(q+e+1)] ++ R.tail

where r=R.headD 0. Every paired reset removes two following left digits; the last pair in odd case absorbs zero, not one. Therefore the number of right runs is max(2, old depth-1). The cost is

    (6k+6+5(m-1)) + q(9+6(m-1)) + 3q(q-1)
       + e(9+6A) + 8+A.

This is an exact arbitrary-tail renewal, not an orbit fit. With odd first run and no second run, the terminal odd rule gives left 1,0,1^j, blank right, and reset [1,0] then odd inner [1,3] puts the machine in the positive-reset normalizer below.

## 3. Every blank-left depth-one or depth-two section renews safely

Positive-reset normalizer: if the left word is nonempty positive digits with all nonleading digits 1 or 2, at a reset each second digit 1 uses the paired reset/transfer to remove two digits following the head, summing the third into the head; the implicit third zero is allowed. A second digit 2 deletes the first two digits and stays at a reset. Every nonterminal step decreases the number of positive digits. Eventually there is a single positive digit (reset it with second zero to reach blank-left phase one), or the left is empty at a reset (reset 00 then transfer and reset the resulting positive singleton). No gap exceeds three. It is valid also with blank right and with arbitrary valid right depth.

Singleton even n=2h: even terminal, reset 00 and transfer 3 give positive reset 4,1^(h-1), blank right, so apply normalizer. Singleton odd: §2. Odd-first depth two: §2.

For first even n=2h and bottom m multiple of 3, first sweep gives 00, W with W=1^h, phase one [m]. We use the exact marker reductions from MARKED_ZERO.md, now with W a finite positive word, rather than a bad suffix.

* Odd m=2j-1: terminal sweep followed by reset [1,0], odd inner [1,3], reset [2,2] gives 1^(j-1),0,W at reset with right [2,3]. Normalize the zero: j odd erases it, leaving only positive left digits; j even exposes W and right [A,3A+2,3], A=j/2.
* Even m=2j: terminal even, reset 00, transfer 3 gives 4,1^(j-1),0,W at blank reset. For j even erase the zero and normalize the positive word. For j odd expose W and right [A,3(A-3)], A=(j+7)/2.

In both exposure cases W starts with 1 and has only 1s. If A is odd, one inner sweep gives a positive reset word, all nonleading digits 1/2, and the normalizer finishes. For [A,3(A-3)] and A=2t even, t>=3, the even and terminal odd sweeps followed by the three fixed reset/inner steps give 1^(J-1),0,Q at reset [2,3], J=3t-4, Q=1^(t-1),2,W.tail. If J odd erase zero and finish; if J even expose Q and right [J/2,3(J/2)+2,3].

It remains to consider normalized phase-one states (P,[C,3C+d,e]), with P positive starting 1 and tail 1/2, parameter pairs (d,e)=(2,3),(4,6),(6,6). The scalar recurrence from MARKED_ZERO.md applies verbatim with no trailing marked suffix. Odd C gives positive reset. For even C=2s, two even sweeps and the fixed e=3/6 terminal-reset sequences give 1^(H-1),0,Q, where H=3s+d/2 and Q=1^(s-1),2,P.tail. For odd H erase zero, normalize; for even H expose Q and recurse with C'=H/2,d'=4 if e=3 else6,e'=6. All encountered even C>=4: the only possible initial C=2 would require original m=7, contrary to bottom divisibility. The descending scalar argument in MARKED_ZERO.md excludes the fixed C=6,d=e=6 from the depth-two initial normalizations. Thus after finitely many exact safe macros we obtain a positive reset and then a blank-left phase-one return. This theorem does **not** preserve depth<=2; the finite check sees output depths up to five. It cannot by itself close the authentic orbit.

## 4. Unrestricted renewal is false, even with clean initial gaps

For every integer q>=1 consider synthetic input

    sect [] 1 [8q+2,8,39].

Its right stack satisfies RightGood. The first even sweep costs 24q+5 and produces left 00,1^(4q+1), phase one, right [8,39]. Write this left as [0,0,1] ++ W with W=1^(4q). The following *suffix-independent* finite prefix certificate is checked by general_gap.cjs, tracePrefix():

    sect ([0,0,1] ++ W) 1 [8,39]
      -- 284 ordinary wholeStep macros, 9776 primitive transitions -->
    sect W 5 [2,27,57].

No step reads W: for every reset the explicit prefix has length>=2; for every sweep/transfer length>=1. All 284 input gaps are at most 3 and all separators are 1. The final prefix is empty. This is a finite certificate of a universal arbitrary-W transformation, not a claim derived from checking many q. H081Renewal.lean contains the corresponding compact definitional-equality certificate, prepared but not compiled.

For any nonempty right suffix R with all separators 1, start gap5 with L=1^(4q). Reset [1,1] gives g2, left 1^(4q-2), right [1,3]++R with separators 1,2, then transfer 1 yields g3, left 2,1^(4q-3), right [3]++R with leading separator 2. Perform p=2q-1 paired resets, the last combining the head with an implicit zero. The right leading run is now 3+3p=6q; the left singleton is 2+(p-1)=2q. The next reset with b=0 gives blank left, g1, right [2q,6q+3]++R with separators 1,2. Even sweep 2q consumes the first run. Odd sweep 6q+3 then consumes two zeros and exposes R with g0. This is exactly a B0 with first right bit 1. Every transition to that point is defined. The next B0 transition enters undefined C1.

Cost from gap5 to g0 is

    10+5 + (3p^2+18p) + (8+2q) + (6q-1) + (18q+10)
      = 12q^2+50q+17.

Combining all prefixes gives precisely 12q^2+74q+9799 defined primitive transitions before C1, or 12q^2+74q+9798 before the final B0 step. For a completion assigning halt to C1, the synthetic input halts at the corresponding next transition (depending on halting-step convention). For other completions no claim beyond reaching C1 is made. Crucially these are *not blank-tape inputs*. In particular the starting right stack violates RightProtected.second from H081RightProtection.lean, since 8 is nonbottom and the top run even. Therefore this negative result does not contradict the established conditional invariant. It rules out a blanket proof based only on blank left, RightGood and a well-formed gap; it suggests focusing on exclusion of unprotected small right runs and the actual rooted renewal domain.

## 5. Checks and next action

Run node general_gap.cjs. The finite prefix certificate reports 284 macros (18 gap0, 34 gap1, 109 gap2, 123 gap3), maximum explicit left prefix length 44, cost 9776. It independently simulates primitive TM transitions from q=1..32 synthetic inputs and verifies the exact undefined C1 time (q=1: 9885, q=32: 24455). The depth-two return check covers n=1..80 and m=3,6,..,240 (6400 configurations), no gap escape, max macros 478, output depth up to 5. These bounded checks support, but do not replace, the symbolic proofs.

**Next:** seek a closed authentic renewal domain which maintains at least the right small-even protection, or classify actual primary marker births and their rooted tails. Do not try to prove unrestricted blank-left safety or repeat the already refuted all-marker invariant. Neither the return theorem nor the synthetic counterexample proves a blank-root machine decision. Formal Lean compilation and original-source closure remain outstanding.
