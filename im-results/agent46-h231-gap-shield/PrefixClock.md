# Prefix-stripped H231 return and terminal-feedback frontier

Use the paired-return theorem in PairedReturn.md. Let P=X^2Y^4, and write an empty-B right word uniquely as

    R=(Y^4)^e P^n T, e in {0,1},

taking the maximal P prefix after the optional leading Y^4. If the prefix is nonempty and T is nonempty, T starts X, and its initial effective k in the scan is its initial X exponent plus 2.

For each complete P block scanned at k=4, m=4, A3 costs17 and A1 costs13, depositing 1,2,2; reverse B costs8. Its exact output is Y^4X^2, cost38. A leading Y^4 starts at virtual k=2, m=4, deposits one 2 over the empty left context, and emits X^2, cost30 (=13+13+4).

If T's paired map is F(T) with clock c including the virtual-root correction +3, then the whole ordinary return has clock c+38n+30e. Its output is:
- e=0,n>0: Y^4 P^(n-1) X^2 F(T)
- e=1: P^n X^2 F(T)

Normalize X^2 F(T)=P^j T'. The new representation is (1-e,n-(1-e)+j,T'). With e=n=0 just apply F(T) and normalize directly; with T empty use the direct paired map. Every statement is for nonexceptional paired returns. The derivation is word substitution in the exact paired theorem; the arbitrarily long homogeneous prefix need not be materialized or iterated for ordinary returns. This avoids a substantial repeated sweep in the authentic computation.

## Authentic finite frontier

The reproducible model paired_return.py counts successful primitive moves, with root #1 at the blank three-move B([],YY) configuration. The first five terminal-feedback entries occur at roots #1,#3,#8,#14,#127. Root #128 (after the fifth repair) has clock 113714 and 124 right runs; no stripped P prefix. From that root, the exact prefix-stripped ordinary map advances 11674 further complete returns to **root #11802, clock 874896328**, with prefix e=0,n=2938 and 5908 remaining runs. The terminal suffix ends

    X^3 Y^10 X^3 Y^6 X^2 Y^10 X^2 Y^8.

The sixth terminal-feedback repair was completed using the stable counted rules plus the arbitrary-left paired transfer for all-even A entries. It returns at **root #11803, clock 1109372293**, with 11773 right runs and no stripped prefix. The final suffix is

    X^2 Y^6 X^2 Y^6 X^2 Y^10 X^3 Y^2 X^2 Y^12 X^2 Y^8.

This is finite model evidence, not a fully kernel-replayed blank-run certificate, and not a nonhalting proof. It disproves the tempting conjecture that after root128 the ordinary paired branch is permanent. A prepared even-run root can still exit at B4; neither large terminal run length nor small terminal effective k suffices without context restrictions. For example even-run roots X^2Y^6X^3Y^2 and Y^12X^5Y^8 have first-adjacency exits.

## Formal status and next action

H231.lean was compiled locally with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a). It defines the literal two-sided Boolean-stream machine and proves the root, all local primitive clocks, all five stable A rules, both B3 elimination rules, arbitrary 22 removal, even/odd deposit removal, triple sweep and deposit parity. Its printed axiom profiles are empty or [propext, Quot.sound]; no sorryAx. This is a standalone literal-machine proof, not an accepted bb6 CI source adapter; the full paired-plan induction and original repository Cover transport are pending.

The remaining decision problem is terminal feedback on the authentic root orbit. Between exceptional entries the exact one-word prefix map suffices, not arbitrary 2-stack search. For terminal repairs, arbitrary-left paired return preserves the context whenever the scan avoids terminal residue2; only repeated terminal feedback within a repair can defeat that compositional contract. Prove an all-time invariant for those exceptional returns, or find a genuine blank halt with exact clock. Do not spend further effort replaying the first billion primitive steps.
