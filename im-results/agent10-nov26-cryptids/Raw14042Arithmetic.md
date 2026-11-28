# Sibling 42: even-bank invariant and source proof obligations

The arithmetic system now has a complete original-source Lean proof of nonhalting for every completion of the one-hole sibling-42 table. A kernel-checked blank entry into B(32,1,1) occurs at primitive time 5,985; all 36 terminal branches are source-connected to the arithmetic step function; the encoded step strictly increases p and therefore takes positive time. CI run 46193542654 compiled the exact closure and audited Raw14042Cover.cover. This is a one-hole Cover for 25 completions, not a complete Raw140 parent Cover.

## Arithmetic closure

The A,B,C sections have homogeneous left exponent p, triplet count n, and tail rank s in 0..5. The large-bank recurrence adds 12 to p and subtracts 11 from z=6n+s. Hence its terminal has n=0 or 1. The existing [Raw14042ArithmeticInvariant.lean](Raw14042ArithmeticInvariant.lean) proves preservation of p>=24, p even, and s<6 for every arithmetic transition, including all 36 terminal cases. Odd mixed A and B terminals are therefore unnecessary for this invariant.

[Raw14042Growth.lean](Raw14042Growth.lean) extends that prior result: every arithmetic step increases p by at least 12; the orbit starting at B(32,1,1) satisfies p>=32+12k at section index k. Its conditional `root_unbounded` proves that every primitive prefix of M42 exists once a section encoding, its exact root equality, and a positive-time source step theorem are supplied. This eliminates the need for further bounded scans of the arithmetic model.

## Authentic entry

[Raw14042Entry.lean](Raw14042Entry.lean) proves `run M42 5985 primBlank = some rootS5.prim` with rootS5 = BR(5^32,64464). Five exact RLE macro segments (256,256,256,256,152 events after the first two primitive steps) have primitive costs 1045,779,769,773,2617. This short certified root bypasses the earlier longer entry route via A(12472,0,3).

## General D return

[Raw14042DGeneral.lean](Raw14042DGeneral.lean) proves for arbitrary k,h and initial B-tail s, provided k+h is odd:

    DL(6^k4,4^h tail(s))
       -> BR(5^(2(k+h)+2),(644)^floor((k+rank(s))/6) tail(t)),
    rank(t) = (k+rank(s)) mod 6.

The common-table dIter/dEndE/eEven composition is lifted to M42. This directly provides all odd-total D auxiliary returns, including h=11, and the D phase of C315 (k=p+2,h=1,rank(s)=2), whose result is B(2p+8,floor((p+4)/6),(p+4)%6). All ten terminal-to-D paths are now composed in `Raw14042DTerminals.lean` (6e0102cc).

## Terminal source progress

All 36 terminal families are now source-connected to the arithmetic step: ten D routes in `Raw14042DTerminals`, the even C and direct returns in `Raw14042CTerminals`, the odd B routes in `Raw14042BTerminals`, and the mixed B62542/C35221 routes in `Raw14042MixedTerminals`. The previously missing even B exit is `Raw14042MixedExitEvenB.bEvenExit`, consumed by `Raw14042MixedTerminals.b0r5_mod0`. The common `Raw14042TerminalReach.terminal_reach` and `.step_reach` theorems assemble these branches into the arithmetic step function. This complete source closure was compiled in run 46193542654; no terminal branch remains outstanding for sibling 42.

## A5215 resolved for both even-exponent classes

For p>=24 even, let j=(p-8)/2. [Raw14042AMixedTerminal.lean](Raw14042AMixedTerminal.lean) proves the exact common depletion into BL([],2^(j+6)46 4^(j+3)(644)^floor((j+5)/6)tail(s)), rank(s)=(j+5)%6. [Raw14042MixedOuter.lean](Raw14042MixedOuter.lean) supplies exact framed conversions and repeated pumps. When j is odd, `a5215_mod2` returns B(2p+6,floor((j+5)/6),(j+5)%6). When j is even, [Raw14042AMixedEven.lean](Raw14042AMixedEven.lean) supplies a new 66 boundary sweep, D iteration, two E banks and two consumed 644 triplets; `a5215_mod0` returns B(3p+20,p/4-1,1). Both theorems are source-level Reach M42 results and are included in the source-accepted sibling-42 Cover below. The new intermediate sweep theorems require only [propext, Quot.sound]. Commits 7dc9d1bb and 8ed47fed. They do not by themselves close the full Raw140 parent.

## Mixed terminal closure

The prior exact local proof `Raw14042ExtraTail.return11` provides

    AR(3^p2,(115)^(n+2)11) -> AR(3^(p+12)2,(115)^n542), p>=1.

The 49-step framed prep ER(1X,11)->EL(3X,542) is combined with transferMany42 and start42. This returns the C35221 exceptional exit to the ordinary A-bank.

For C35221 p even, the checked mixed D pair gives a=b=p/2+1 after the residual 6 is consumed. In detail, j=(p-4)/2, a=3+j, (n,s)=divmod(j+2,6). After phase1 the configuration is DL(4,4^(a+1)05 1^(a-1)5(115)^n s). If a odd (p divisible by 4), dEndE and eIter leave a single four before 05. The common marker conversion followed by odd pumping of the ones produces A(2p+10,n,s). If a even (p = 2 mod 4), eEven yields BR(5^(2a+4),05 1^(a-1)5(115)^n s). The 20-step prefix enters ER(1115^(2a+3),1^(a-1)5(115)^n s). The remaining coupled bank rotates the A suffix and generates exceptional tail 11, with output AR(3^(3p+26)2,(115)^floor(p/4)11). Applying return11 yields A(3p+38,p/4-2,0). The outer composition is now kernel-checked in `Raw14042MixedExitEvenC.cEvenExit` (p=4k+6 gives A(12k+44,k+1,11) before return11). `Raw14042MixedFront.cDeplete` and `.bDeplete` establish both arbitrary-length mixed depletions; `Raw14042MixedExitOdd.cExit` and `.bExit` establish the complementary odd-bank exits with arbitrary suffixes. All five new reachability laws require only propext and Quot.sound. The even-B exit is `Raw14042MixedExitEvenB.bEvenExit`; terminal assembly and the positive-time source step are accepted in runs 46134838347 and 46193542654. No terminal obligation remains for sibling 42.

Prior local mixed proof modules: Raw14042Mixed, Raw14042BMixed, Raw14042BMixedEnd, Raw14042Word, Raw14042AWord, Raw14042DMixed. Related dossiers Raw14042Mixed.md, Raw14042BMixed.md, Raw14042Word.md, Raw14042DMixed.md. All large-bank and terminal source paths are now linked to the arithmetic step function for sibling 42; the full nine-hole Raw140 parent remains open.

## Source-accepted one-hole Cover

The exact partial table is `FAR.fromCodes [7,21,11,12,15,1,6,18,4,17,3,24]` (one undefined transition, hence 25 compatible completions). In this FAR encoding, code 24 is the unassigned sentinel (`FAR.fromCodes` maps every code ≥24 to an unconstrained slot), not an assigned halt; `table_eq` kernel-checks that this is exactly `partialTable M42`. The sole hole is F1, so the theorem covers all 25 possible completions. `Raw14042Positive.forever` proves the original machine runs forever from blank. `Raw14042Cover.never` transports that fact to every compatible completion, and `Raw14042Cover.cover` packages the result as `Cover (WeightedBound B) p` for every natural B.

Original-source CI run **46193542654** on source revision `a3c34a7db51d301ea11c6ea25385d83c7a9d4318` compiled **112 project modules from one root** with Lean 4.36.0-rc2. Artifact **15282836536**, SHA-256 `7f4c053bfdf000cc5f06917bee12c244b9b732f6ce60c307fd7af9b96dfd81ce`. The exact audited declarations `Raw14042Positive.step_plus`, `.forever`, `Raw14042Cover.table_eq`, `.never`, and `.cover` use only [propext, Classical.choice, Quot.sound]; the audit completed successfully. The table adapter now explicitly imports and qualifies `Raw140VariantTransfer.M42` in `Raw14042Cover.lean`, fixing the previous Cover-root elaboration failure without changing the mathematical theorem.

This discharges one one-hole leaf of the deeper Raw140 three-hole refinement. More strongly, the full `raw140-three-hole-all` source gate already accepted the 12-leaf refinement in run **46134838347** (artifact **15260398094**, SHA-256 `0f27ca1194296474a22db03e3581c7ef1f9b1e02e9a4713bcac849a52e5d581d`). That run compiled 212 project modules from one root and audited Raw14036, Raw14086, Raw14042, siblings 28/39/77/81/88, and `BB6.Agent10Raw140ThreeHole.cover` with only [propext, Classical.choice, Quot.sound]. The 12 exact remaining one-hole leaves are preserved in the artifact's `raw140-three-hole-pending.json`. Run 46193542654 separately revalidates the current Raw14042 source after the table-adapter fix. This still does **not** establish a complete Cover of the nine-hole Raw140 canonical parent or change Canonical38.
