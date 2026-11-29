# H081 marked-zero dynamics: exact birth and exposure reductions

**Status.** Paper derivations from the exact numerical section equations in H081Section.lean; targeted executable checks in marker_fate.cjs. Not yet Lean-checked. The previous locally checked conditional nonhalting adapter is unchanged; this now gives a complete exact fate decision for residual right stacks of depth at most two, and a separate universal 421-step pumping cylinder. It reduces the remaining reachability question, but does not decide H081 or establish a Cover.

## 1. The right object to track

Use the section coordinates of WHOLE_RUN.md, with implicit trailing zero digits. Let P(W) mean that W begins with one of 12, 112, 1112, 11112, 11012, 11110, as in H081SpacingPatterns.lean. A *bad marker* is a particular occurrence of a zero digit followed by W with P(W). A first spacing threat requires a reset with left word a,0,W, a>0, so it consumes that marker and exposes W at phase one. The initial word [1] has no bad marker. Importantly, absence of every bad marker is **false** on the actual orbit: the first two new markers below are created at macro indices 44 and 135 (zero-based input, initial section after one primitive step).

The arguments use the prior conditional invariants only on the prefix preceding a first spacing threat: RightGood, SmallInvariant, LanguageClean, ShortClean and RightProtected. Their combined step induction was already established in the numerical model. No claim is made about their persistence after a threat.

## 2. Exact classification of birth events

Reset only deletes a prefix; phase two changes only the leading digit to a positive sum. An odd inner phase-one sweep inserts only positive digits (the second right run is at least three). None creates a new bad marker. Even phase-one and odd terminal phase-one sweeps have left output

    0,0,1^k,(a+1),L    or    1,0,1^k,(a+1),L

respectively, where the input left word is a,L and n=2k+2 or 2k+1. Only the second new digit can be a new bad marker: the even first zero is followed by zero. Markers in the untouched tail L retain their pattern. Set W=1^k,(a+1),L.

PhaseSmall gives a<=1. If a=1, then P(W) holds exactly for k=1,2,3,4. A phase-one state with leading 1 can only arise from a positive reset with b=0 (even sweeps instead output leading 0); the right stack therefore has at least two runs. Thus odd terminal births with a=1 cannot occur. This leaves even n=4,6,8,10.

If a=0, PhaseZeroPair gives L.headD 0=0. Inspect the first five digits of W=1^(k+1),L. The only possibilities for P(W) are k=3 (prefix 11110), or k=1 and L begins 012 (prefix 11012). The latter is a *copy* of an existing bad marker at the head of L, with original marked suffix beginning 12. Bottom divisibility excludes odd terminal k=3 (n=7). Even k=3 means n=8, necessarily nonbottom. RightProtected.first then gives No00 on the whole input left word; its initial pair 00 forces every subsequent digit to be zero.

Therefore all primary births (not copies) are:

| Input | New marker suffix | Right tail after the sweep |
| --- | --- | --- |
| phase one, all-zero left, n=8 | 1111 followed by zeros | nonempty |
| phase one, a=1, n=2k+2, k in 1..4 | 1^k,2,L | nonempty |

Copies can occur only at a=0,k=1, L starting 012: even n=4 or odd terminal n=3. This classification is exact under the stated hypotheses. The n=3 copy is immediately exposed by the next blank-right reset (leading 1, second digit 0). A first-ever marker cannot be a copy.

### Excluding blank-right primary birth predecessors

Each primary birth must have been entered by a positive reset with b=0. For a=1 this follows from the phase-one entry classification. For a=0,n=8 the preceding even sweep is impossible because it inserts a positive digit after 00, contrary to No00 on the whole input. The predecessor is therefore either a reset with left [8] up to padding, or with prefix n,0,1 for n=4,6,8,10.

Neither can be a blank-right reset on a pre-threat prefix. More generally:

* a blank-right state with a>1 and prefix a,0,1 is impossible;
* a blank-right state with a>0, all remaining left digits zero, and a=2 mod 3 is impossible.

Proof: the initial section is [1]. Reset outputs have nonempty right. The even terminal sweep outputs 00; the odd terminal sweep outputs 10 and another positive digit; an odd inner sweep exhausting the right has a positive second digit (either a replicated one or a+1). These possibilities cannot supply either target. The only remaining entry is a phase-two transfer exhausting a singleton right run n. Its phase-two input itself necessarily comes from a reset with a=b=0: a positive reset prepends a run and gives at least two right runs, and a zero reset gives gap two only for b=0. Other transitions never output gap two. Write the predecessor left word 0,0,u,V. No02 gives u<=1, and RightGood gives n=0 mod 3. The blank-right output left word is u+n,V, which excludes the second target by congruence. For the first target, V must begin 0,1. If u=0 then the predecessor has adjacent zeros followed by a nonzero digit in its left tail, contrary to No00. If u=1 then the predecessor contains 0101, contrary to LanguageClean. This proves both claims, including implicit padding. Consequently every primary birth has an authentic **nonempty** right stack in the preceding reset. If that stack is r,R, the residual stack immediately after birth is (r+3),R. This excludes all primary births with residual stack [3]; no independent assumption about the size of the left word is needed.

## 3. Exact suffix-independent marked-prefix dynamics

Mark the zero itself; represent the left word as U ++ [0] ++ W. Until the marker is erased or exposed, all transition rules depend only on U, the gap, and the right stack. This is an exact projection, not a finite-window abstraction.

* In reset phases with |U|>=2, apply the ordinary reset to U; the marked zero and suffix stay untouched. At |U|=1, the marker is the second digit: if U[0]>0, the reset exposes W in phase one; if U[0]=0, the reset removes the marker and enters phase two. At |U|=0 the reset consumes the marker as its first digit.
* In phases one and two, if U is nonempty, apply the usual leading-digit replacement to U alone. Otherwise the marked zero itself becomes positive (or is replaced); the original marker is erased.

No trimming of U is allowed: explicit zero digits preceding the marker count. This yields a deterministic marker-fate problem with initial U=[0], gap one and the residual right stack for every even birth. For an odd terminal copy the initial U=[1], gap zero, so exposure is immediate. An erased marker need not imply overall machine safety: other markers, copies or a prior guard failure can remain. The projection also reports undefined transitions rather than treating them as proof of safety.

## 4. Reset normalizer and immediate odd-run fate

For a reset with left A,1^h,0,W and A>0, use the existing paired reset / phase-two transfer theorem (H081Section.lean, sect_reset_pairs). A pair removes two following ones, increments A by one and boosts the right head by 3; for a blank right it creates a head 3. The q-pair cost is 9q+6Aq+3q(q-1). After q=floor(h/2) such pairs, if h=2q the next reset exposes W in phase one; if h=2q+1, one additional paired reset combines the leading A+q with zero, erases the marker and leaves A+q,W. The terminal cases use the same resetOut and wholeStep formula, including the initially blank right.

Start immediately after an even birth: left 0,0,W, phase one.

* If the residual right starts odd m=2k+1 with a following p and possibly further runs, the odd inner sweep gives p-1,1^(k+1),0,W. Since p>=3, apply the normalizer. Exposure occurs exactly for m=3 mod 4, erasure for m=1 mod 4.
* If the residual right is the singleton odd m (necessarily divisible by 3), write j=(m+1)/2. The terminal sweep gives 1,0,1^j,0,W at blank right. Reset [1,0] creates right [1,3]; its n=1 odd inner sweep gives 2,2,1^(j-1),0,W at blank right. Reset [2,2] gives 1^(j-1),0,W, gap three and right [2,3]. Apply the normalizer with A=1,h=j-2. Again exposure iff m=3 mod 4.

These are statements about the deterministic section sequence up to the marked event; an intervening spacing threat is also a failure of the intended invariant. For a primary birth immediately followed by an odd run, the authentic reset predecessor's nonempty right head r must therefore avoid r=0 mod 4 in any globally threat-free orbit (m=r+3). The r=2 mod 4 branch erases this particular marker. The r odd branch requires further analysis.

## 5. Complete depth-one/depth-two marker solver

**Positive-prefix parity lemma.** Suppose a reset has left U,0,W, where every digit of U is positive, each nonleading digit is 1 or 2, and the marked zero is the one before W. If |U|=1 it is exposed; if |U|=0 it is erased. Otherwise second digit 1 invokes the reset/phase-two pair: if the third digit is inside U, the pair retains a positive head and removes two digits from U; if it is the marker, the pair erases it. Second digit 2 simply removes the leading two digits and returns to a reset. Thus exposure occurs iff |U| is odd. This is independent of the right stack and the actual values of the positive leading digits. All intermediate gaps are defined; an erased marker may coexist with another guard violation.

For a single residual even run [2h] (bottom divisibility means h is a multiple of 3), the even terminal sweep gives 00,1^h,0,W at blank right. Reset 00 and the ensuing phase-two transfer give 4,1^(h-1),0,W at blank right. The parity lemma gives exposure iff h odd. Single odd and any odd first run are covered in §4.

For two residual runs [2h,m] (h>=1, m positive multiple of 3), the solver below covers both parities of m. The table gives a closed form or a scalar recursion, not a depth-bounded search. Write E for exposure of this marker, D for erasure. A normalized state N(C,d,e,P) is phase one, right [C,3C+d,e], and left P,0,W, where P starts with 1 and its remaining digits are 1 or 2. Its fate only depends on p=|P| mod 2.

### Odd bottom

| Bottom m | Exact fate or reduction |
| --- | --- |
| m=1 mod 4 | E iff h even, else D |
| m=3 mod 8 | A=(m+1)/4 (odd), k=(A-1)/2. E iff h=k mod 2, else D |
| m=15 mod 16 | E iff h odd, else D |
| m=7 mod 16 | t=(m+1)/8 (odd), C=(3t+1)/2. N(C,4,6, 1^(t-1),2,1^(h-1)). |

Proof: the first even sweep inserts 00,1^h before the original marked zero. The odd terminal m, followed by reset [1,0], odd n=1,p=3 and reset [2,2], gives left 1^(j-1),0,1^h,0,W with right [2,3], j=(m+1)/2. Normalize the first (newer) zero with A=1 and h'=j-2. If j odd, that zero is erased, leaving a positive head followed by 1^h and the original zero. Hence E iff h even.

If j even, the newer zero is exposed, yielding phase-one left 1^h,0,W and right [A,3A+2,3], A=j/2=(m+1)/4.

For A odd the inner sweep yields head 3A+1, then 1^k,2,1^(h-1),0,W, with right [3], k=(A-1)/2. The positive prefix has length k+h+1, so E iff h=k mod 2.

For A even write A=2t, so m=8t-1. The next two even sweeps consume 2t and 6t+2, followed by terminal 3, reset [1,0], inner n=1,p=3 and reset [2,2]. The resulting reset word is 1,0,1^(3t+1),0,1^(t-1),2,1^(h-1),0,W, right [2,3]. Reset [1,0], inner n=1,p=5 and reset [4,2] now give 1^(3t),0,1^(t-1),2,1^(h-1),0,W, right [4,6]. Normalize the next zero with A=1 and h'=3t-1. If t even, erase it, leaving a positive head, 1^(t-1),2,1^(h-1),0,W. Its positive prefix has length t+h, so E iff h odd. If t odd, expose it with leading right C=(3t+1)/2, and old right head 4 boosted by 3C. This is the last table row. For m=39 (t=5) the intermediate phase-one word begins 11112, so such a birth necessarily violates spacing safety irrespective of eventual marker fate.

### Even bottom

Write m=2j, where j is a positive multiple of 3.

| Condition | Exact fate or reduction |
| --- | --- |
| j even | E iff h even |
| j odd, A=(j+7)/2 odd | E iff h=(A-1)/2 mod 2 |
| j odd, A=2t, t odd | E iff h even |
| j odd, A=2t, t even | C=(3t-4)/2. N(C,2,3, 1^(t-1),2,1^(h-1)). |

The two even sweeps give 00,1^j,0,1^h,0,W at blank right. Reset 00 then transfer 3 give 4,1^(j-1),0,1^h,0,W, blank right. If j even the newer zero is erased and the positive-prefix parity lemma gives the first row. If j odd, q=(j-1)/2 pairs then a reset expose the newer zero, giving left 1^h,0,W, phase one, right [A,3(A-3)] with A=q+4=(j+7)/2. Odd A is an inner sweep to a positive prefix of length h+(A-1)/2+1. For even A=2t the next even sweep followed by terminal 6t-9, reset [1,0], inner n=1,p=3 and reset [2,2] gives 1^(J-1),0,1^(t-1),2,1^(h-1),0,W, right [2,3], J=3t-4. If t odd (J odd), erase the newer zero and use parity (positive prefix length t+h). If t even, expose it with C=J/2 and right [C,3C+2,3]. For m=18 (t=4), this intermediate phase-one word begins 1112, hence forces a spacing threat.

### Scalar recursion resolving all normalized states

The allowed parameter pairs (d,e) are (2,3), (4,6), (6,6), C>=4. Let p=|P| mod 2.

* If C odd, an odd inner sweep produces a positive reset prefix of length |P|+(C-1)/2+1. Return E iff p+(C-1)/2 is even, else D.
* If C=2s even, set H=3s+d/2 and q=(p+s-1) mod 2. If H odd, return E iff q=0, else D.
* If C=2s even and H even, replace (C,d,e,p) by (H/2, d', 6, q), where d'=4 if e=3, d'=6 if e=6. Repeat, unless C=6,d=6,e=6 (the pumping case below).

Derivation of the even step: two even sweeps give 00,1^H,0,Q,0,W with Q=1^(s-1),2,P.tail, and singleton right [e]. In the e=3 case, terminal 3, reset [1,0], inner 1/3, reset [2,2], reset [1,0], inner 1/5 and reset [4,2] give 1^(H-1),0,Q,0,W, right [4,6]. In the e=6 case, terminal even 6, reset 00 and transfer 3 give 4,1^2,0,1^H,0,Q,0,W at blank right; one pair then reset exposes 1^H with right [5,6]; inner 5/6 gives 5,1^2,2,1^(H-1),0,Q,0,W at blank right; one pair then reset [6,2] gives 1^(H-1),0,Q,0,W, right [6,6]. In both cases normalize the newer zero. If H odd, erasure leaves a positive leading digit plus Q, so parity gives E iff |Q| even. If H even, exposure gives phase one with Q, first right H/2 and second boosted by 3H/2. Since s>=2, Q starts with 1 and its remaining digits are 1 or 2. Its length is |P|+s-1.

For C>6, every recursive C'=(3C+d)/4 is strictly smaller than C. For C=4,d=4 the next state has C=4,d=6 and terminates; all other C=4 or C=6 cases terminate except the fixed pair (6,6,6). No valid depth-two initial state enters that fixed pair: initial normalized d is 2 or 4; an incoming d=4 to d'=6 would require (3C+4)/4=6, impossible in integers, while incoming d=6 requires C=6 already. Thus **every depth-one or depth-two marked right stack satisfying RightGood has a finite exact fate decision** (for depth two odd first use §4). This decision alone does not classify which stacks occur at authentic primary births. All formulas are finite integer recursions with a proven descent, not finite experimental cutoffs.

### A separate exact pumping cylinder

The fixed normalized case (C,d,e)=(6,6,6) is an actual whole-section loop. It does not require a marker or a restriction on the untouched left tail. For every list L of natural digits,

    sect (1::L) 1 [6,24,6]
      -- 421 primitive transitions / 23 wholeStep macros -->
    sect (1::1::2::L) 1 [6,24,6].

The explicit path is given by the even step above with s=3,H=12; Q=1^2,2,L. None of the 23 macros inspects L. The exact primitive cost vector is

    [17,71,17,8,15,13,20,13,43,14,25,16,10,5,11,10,12,15,13,20,14,25,14]

and sums to 421. Repeat with L replaced by 1::2::L; for every k there are 421k defined primitive transitions. Thus any compatible completion of H081 reaching this cylinder from blank is nonhalting. The prepared Lean module H081MarkedPump.lean states the exact universal section run, its LiveAt iteration and original-machine implication. **Not yet compiled**: local shell startup unavailable and no dispatch connector action. No proof that the authentic blank orbit enters this cylinder; in fact its return starts 112, so a prefix already verified to avoid SpacingThreat cannot enter it far enough to finish the first loop. This is a useful alternative safe-nonhalting basin, not an authentic decision.

## 6. Reproducibility and remaining quantifier

Run node marker_fate.cjs. It checks the five-digit birth algebra on bounded tails, tests the odd-run and initial two-run reductions across bounded integer parameter ranges, and finds the first two actual marker births without rerunning the trillion-step prefix. Run node marker_scalar.cjs for the complete depth-two solver checks: 200 single even, 4,800 two-run cases (bottom m<=1200, h<=12; 2,400 exposed and 2,400 erased), 1,450 normalized-state checks, five arbitrary-tail pump instances with exact 421 cost. They are:

- macro input 44: all-zero left, right [8,21], new suffix 1111 with implicit zero padding; the residual [21] erases the marker in 14 further macros.
- macro input 135: phase-one leading 1, right [4,14,3], new suffix 12; the residual [14,3] erases the marker in 14 further macros (two-run formula h=7,m=3).

Neither marker is evidence of an actual spacing threat. The old proposed invariant excluding all markers is falsified by these exact short examples. The new unbounded case formulas are justified by the symbolic equations above, not by the bounded tests.

**Next proof:** constrain right stacks at primary births in the authentic orbit, and exclude exposure (including copy births). For depth at most two, the scalar algorithm now decides every marker fate, so the new obligation is exact authentic birth-stack membership in its erasure families, not further enumeration of these contexts. Deeper stacks and copy births remain open. Do not generalize marker erasure to all markers or to the full H081 decision without the corresponding rooted induction. Source-level Lean compilation and original-module adapter remain outstanding. No result is promoted to results/ and no Canonical37 decrement follows.
